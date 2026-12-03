import Control.Concurrent (forkIO, newEmptyMVar, putMVar, takeMVar)
import Control.Monad (replicateM_, unless)
import GHC.Stats (RTSStats (..), getRTSStats)
import System.Mem (performGC)

main :: IO ()
main = do
  first <- newEmptyMVar
  done <- newEmptyMVar
  _ <- forkIO $ do
    performGC
    putMVar first ()
    replicateM_ 999 performGC
    putMVar done ()
  takeMVar first
  replicateM_ 10000 $ do
    s <- getRTSStats
    unless (mutator_cpu_ns s == cpu_ns s - gc_cpu_ns s - nonmoving_gc_cpu_ns s) $
      error "CPU time does not match the statistics snapshot"
    unless (mutator_elapsed_ns s == elapsed_ns s - gc_elapsed_ns s) $
      error "elapsed time does not match the statistics snapshot"
  takeMVar done
