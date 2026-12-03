#include "Rts.h"
#include "linker/elf_util.h"

#if defined(OBJFORMAT_ELF)

#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED) && \
    defined(linux_HOST_OS) && defined(x86_64_HOST_ARCH)
GHC_STATIC_ASSERT(sizeof(ElfSymbolTable) == 40 &&
                  offsetof(ElfSymbolTable, index) == 0 &&
                  offsetof(ElfSymbolTable, symbols) == 8 &&
                  offsetof(ElfSymbolTable, n_symbols) == 16 &&
                  offsetof(ElfSymbolTable, names) == 24 &&
                  offsetof(ElfSymbolTable, next) == 32 &&
                  sizeof(ElfSymbol) == 32 &&
                  sizeof(unsigned long) == 8,
                  "Rust ELF symbol layout");
RTS_PRIVATE ElfSymbolTable *ghc_rust_find_symbol_table(
    ElfSymbolTable *table, unsigned index);
RTS_PRIVATE ElfSymbol *ghc_rust_find_elf_symbol(
    ElfSymbolTable *table, unsigned long index);

ElfSymbolTable *
findSymbolTable(ObjectCode * oc, unsigned symbolTableIndex) {
    return ghc_rust_find_symbol_table(oc->info->symbolTables, symbolTableIndex);
}

ElfSymbol *
findSymbol(ObjectCode * oc, unsigned symbolTableIndex,
           unsigned long symbolIndex) {
    return ghc_rust_find_elf_symbol(findSymbolTable(oc, symbolTableIndex),
                                    symbolIndex);
}

#else

ElfSymbolTable *
findSymbolTable(ObjectCode * oc, unsigned symbolTableIndex) {
    for(ElfSymbolTable * t=oc->info->symbolTables; t != NULL; t = t->next)
        if(t->index == symbolTableIndex)
            return t;
    return NULL;
}

ElfSymbol *
findSymbol(ObjectCode * oc, unsigned symbolTableIndex,
           unsigned long symbolIndex) {
    ElfSymbolTable * t = findSymbolTable(oc, symbolTableIndex);
    if(NULL != t && symbolIndex < t->n_symbols) {
        return &t->symbols[symbolIndex];
    }
    return NULL;
}

#endif

#endif
