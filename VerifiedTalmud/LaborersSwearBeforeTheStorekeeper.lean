import VerifiedTalmud.Catalog
/-! 47b:9. The first flag marks the storekeeper’s presence, the second a laborer inclined to lie. They swear before the storekeeper, so that a false oath would shame them. The flags are as before. Without the storekeeper present nothing deters a false oath. -/
namespace Talmud.LaborersSwearBeforeTheStorekeeper
open Catalog

def words : List String := ["אמר", "רבא", "פועלים", "נשבעין", "לבעל", "הבית", "במעמד", "חנוני", "כי", "היכי", "דליכספו", "מיניה"]

abbrev deterred (storekeeperPresent wouldLie : Bool) : Bool := storekeeperPresent && wouldLie

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 2 = ["במעמד", "חנוני"]) ∧
    (deterred true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 8).take 4 = ["כי", "היכי", "דליכספו", "מיניה"]) ∧
    (deterred false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.LaborersSwearBeforeTheStorekeeper
