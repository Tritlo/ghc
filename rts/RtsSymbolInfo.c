/* -----------------------------------------------------------------------------
 *
 * (c) The GHC Team, 2000-2015
 *
 * RTS Symbols
 *
 * ---------------------------------------------------------------------------*/

#include "ghcplatform.h"
#include "Rts.h"
#include "RtsSymbolInfo.h"
#include "HsFFI.h"

#include "Hash.h"
#include "RtsUtils.h"

#include <stdbool.h>

#if defined(USE_RUST_RTS) && !defined(TSAN_ENABLED)
GHC_STATIC_ASSERT(sizeof(SymbolInfo) == sizeof(uint32_t) &&
                  offsetof(SymbolInfo, kind) == 0 &&
                  KIND_WEAK == 2 && KIND_IMPORT == 4,
                  "Rust symbol info layout");

RTS_PRIVATE void ghc_rust_set_symbol_info(StrHashTable **slot,
    const void *label, symbolUpdater updater);
RTS_PRIVATE bool ghc_rust_is_symbol_kind(StrHashTable *table,
    const void *label, uint32_t kind);
RTS_PRIVATE void ghc_rust_update_symbol_kind(StrHashTable **slot,
    const void *label, uint32_t kind, bool set);

void setSymbolInfo(ObjectCode *owner, const void *label, symbolUpdater updater)
{
    if (owner && label)
        ghc_rust_set_symbol_info(&owner->extraInfos, label, updater);
}

bool isSymbolWeak(ObjectCode *owner, const void *label)
{
    return ghc_rust_is_symbol_kind(owner ? owner->extraInfos : NULL,
                                    label, KIND_WEAK);
}

bool isSymbolImport(ObjectCode *owner, const void *label)
{
    return ghc_rust_is_symbol_kind(owner ? owner->extraInfos : NULL,
                                    label, KIND_IMPORT);
}

void setWeakSymbol(ObjectCode *owner, const void *label)
{
    if (owner && label)
        ghc_rust_update_symbol_kind(&owner->extraInfos, label, KIND_WEAK, true);
}

void setImportSymbol(ObjectCode *owner, const void *label)
{
    if (owner && label)
        ghc_rust_update_symbol_kind(&owner->extraInfos, label, KIND_IMPORT, true);
}

void clearImportSymbol(ObjectCode *owner, const void *label)
{
    if (owner && label)
        ghc_rust_update_symbol_kind(&owner->extraInfos, label, KIND_IMPORT, false);
}

#else

/* Generic function to update any extra info fields.  */
void setSymbolInfo(ObjectCode *owner, const void *label, symbolUpdater updater)
{
    SymbolInfo *info;
    if (owner && label)
    {
        info = NULL;
        if (!owner->extraInfos)
            owner->extraInfos = allocStrHashTable();
        else
            info = lookupStrHashTable(owner->extraInfos, label);

        if (!info)
        {
            info = stgMallocBytes(sizeof(SymbolInfo), "setSymbolInfo");
            info->kind = 0;
        }

        updater(info);
        insertStrHashTable(owner->extraInfos, label, info);
    }
}

/* -----------------------------------------------------------------------------
* Performs a check to see if the symbol at the given address
* is a weak symbol or not.
*
* Returns: true on symbol being weak, else false
*/
bool isSymbolWeak(ObjectCode *owner, const void *label)
{
    SymbolInfo *info;
    return owner
        && label
        && owner->extraInfos
        && (info = lookupStrHashTable(owner->extraInfos, label)) != NULL
        && (info->kind & KIND_WEAK) == KIND_WEAK;
}

/* -----------------------------------------------------------------------------
* Performs a check to see if the symbol at the given address
* is an import symbol or not.
*
* Returns: true on symbol being weak, else false
*/
bool isSymbolImport(ObjectCode *owner, const void *label)
{
    SymbolInfo *info;
    return owner
        && label
        && owner->extraInfos
        && (info = lookupStrHashTable(owner->extraInfos, label)) != NULL
        && (info->kind & KIND_IMPORT) == KIND_IMPORT;
}

static void markWeak(SymbolInfo* info)
{
    if(info)
      info->kind |= KIND_WEAK;
}

static void markImport(SymbolInfo* info)
{
    if(info)
      info->kind |= KIND_IMPORT;
}

static void unmarkImport(SymbolInfo* info)
{
    if(info)
      info->kind &= ~KIND_IMPORT;
}

/* -----------------------------------------------------------------------------
* Marks the symbol at the given address as weak or not.
* If the extra symbol infos table has not been initialized
* yet this will create and allocate a new StrHashtable
*/
void setWeakSymbol(ObjectCode *owner, const void *label)
{
    setSymbolInfo (owner, label, &markWeak);
}

/* -----------------------------------------------------------------------------
* Marks the symbol at the given address as import or not.
* If the extra symbol infos table has not been initialized
* yet this will create and allocate a new StrHashtable
*/
void setImportSymbol(ObjectCode *owner, const void *label)
{
    setSymbolInfo (owner, label, &markImport);
}

/* -----------------------------------------------------------------------------
* Clear the import symbol flag.
* If the extra symbol infos table has not been initialized
* yet this will create and allocate a new StrHashtable
*/
void clearImportSymbol(ObjectCode *owner, const void *label)
{
    setSymbolInfo (owner, label, &unmarkImport);
}

#endif
