const HNF: u16 = 1 << 0;
const BTM: u16 = 1 << 1;
const NS: u16 = 1 << 2;
const THU: u16 = 1 << 3;
const MUT: u16 = 1 << 4;
const UPT: u16 = 1 << 5;
const SRT: u16 = 1 << 6;
const IND: u16 = 1 << 7;
const FRM: u16 = 1 << 8;

// Note [Closure flag order]
// ~~~~~~~~~~~~~~~~~~~~~~~~~
// Each position matches its numeric type in ClosureTypes.h. The C table
// uses named initializers. Its source order differs at BLOCKING_QUEUE
// and BLACKHOLE. Update both tables when a closure type changes.
#[unsafe(export_name = "closure_flags")]
pub static CLOSURE_FLAGS: [u16; 66] = [
    0,                    // 0 INVALID_OBJECT
    HNF | NS,             // 1 CONSTR
    HNF | NS,             // 2 CONSTR_1_0
    HNF | NS,             // 3 CONSTR_0_1
    HNF | NS,             // 4 CONSTR_2_0
    HNF | NS,             // 5 CONSTR_1_1
    HNF | NS,             // 6 CONSTR_0_2
    HNF | NS,             // 7 CONSTR_NOCAF
    HNF | NS | SRT,       // 8 FUN
    HNF | NS | SRT,       // 9 FUN_1_0
    HNF | NS | SRT,       // 10 FUN_0_1
    HNF | NS | SRT,       // 11 FUN_2_0
    HNF | NS | SRT,       // 12 FUN_1_1
    HNF | NS | SRT,       // 13 FUN_0_2
    HNF | NS | SRT,       // 14 FUN_STATIC
    THU | SRT,            // 15 THUNK
    THU | SRT,            // 16 THUNK_1_0
    THU | SRT,            // 17 THUNK_0_1
    THU | SRT,            // 18 THUNK_2_0
    THU | SRT,            // 19 THUNK_1_1
    THU | SRT,            // 20 THUNK_0_2
    THU | SRT,            // 21 THUNK_STATIC
    THU | SRT,            // 22 THUNK_SELECTOR
    HNF | NS,             // 23 BCO
    THU,                  // 24 AP
    HNF | NS,             // 25 PAP
    THU,                  // 26 AP_STACK
    NS | IND,             // 27 IND
    NS | IND,             // 28 IND_STATIC
    FRM,                  // 29 RET_BCO
    BTM | SRT | FRM,      // 30 RET_SMALL
    SRT | FRM,            // 31 RET_BIG
    FRM,                  // 32 RET_FUN
    BTM | FRM,            // 33 UPDATE_FRAME
    BTM | FRM,            // 34 CATCH_FRAME
    BTM | FRM,            // 35 UNDERFLOW_FRAME
    BTM | FRM,            // 36 STOP_FRAME
    NS | MUT | UPT,       // 37 BLOCKING_QUEUE
    NS | UPT,             // 38 BLACKHOLE
    HNF | NS | MUT | UPT, // 39 MVAR_CLEAN
    HNF | NS | MUT | UPT, // 40 MVAR_DIRTY
    HNF | NS | MUT | UPT, // 41 TVAR
    HNF | NS | UPT,       // 42 ARR_WORDS
    HNF | NS | MUT | UPT, // 43 MUT_ARR_PTRS_CLEAN
    HNF | NS | MUT | UPT, // 44 MUT_ARR_PTRS_DIRTY
    HNF | NS | MUT | UPT, // 45 MUT_ARR_PTRS_FROZEN_DIRTY
    HNF | NS | UPT,       // 46 MUT_ARR_PTRS_FROZEN_CLEAN
    HNF | NS | MUT | UPT, // 47 MUT_VAR_CLEAN
    HNF | NS | MUT | UPT, // 48 MUT_VAR_DIRTY
    HNF | NS | UPT,       // 49 WEAK
    HNF | NS | UPT,       // 50 PRIM
    HNF | NS | MUT | UPT, // 51 MUT_PRIM
    HNF | NS | MUT | UPT, // 52 TSO
    HNF | NS | MUT | UPT, // 53 STACK
    NS | MUT | UPT,       // 54 TREC_CHUNK
    BTM | FRM,            // 55 ATOMICALLY_FRAME
    BTM | FRM,            // 56 CATCH_RETRY_FRAME
    BTM | FRM,            // 57 CATCH_STM_FRAME
    0,                    // 58 WHITEHOLE
    HNF | NS | MUT | UPT, // 59 SMALL_MUT_ARR_PTRS_CLEAN
    HNF | NS | MUT | UPT, // 60 SMALL_MUT_ARR_PTRS_DIRTY
    HNF | NS | MUT | UPT, // 61 SMALL_MUT_ARR_PTRS_FROZEN_DIRTY
    HNF | NS | UPT,       // 62 SMALL_MUT_ARR_PTRS_FROZEN_CLEAN
    HNF | NS,             // 63 COMPACT_NFDATA
    HNF | NS | UPT,       // 64 CONTINUATION
    BTM | FRM,            // 65 ANN_FRAME
];
