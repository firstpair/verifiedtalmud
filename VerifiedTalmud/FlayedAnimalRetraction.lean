import VerifiedTalmud.Catalog
/-! 55b:13. The flag records the retraction that Rabbi Shimon ben Elazar reports. The testimony about the flayed animal is given in the names of two witnesses, of whom one is in the catalog. -/
namespace Talmud.FlayedAnimalRetraction
open Catalog

def words : List String := ["הגלודה:", "תנו", "רבנן", "הגלודה", "רבי", "מאיר", "מכשיר", "וחכמים", "פוסלים", "וכבר", "העיד", "אלעזר", "ספרא", "ויוחנן", "בן", "גודגדא", "על", "הגלודה", "שפסולה", "אמר", "רבי", "שמעון", "בן", "אלעזר", "חזר", "בו", "רבי", "מאיר"]

abbrev meirPermits (retracted : Bool) := !retracted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 4).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yohanan-b-gudgada» then decide ((words.drop 13).take 3 = ["ויוחנן", "בן", "גודגדא"]) else
  if p = «rabbi-shimon-b-elazar» then decide ((words.drop 21).take 3 = ["שמעון", "בן", "אלעזר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 3).take 6 = ["הגלודה", "רבי", "מאיר", "מכשיר", "וחכמים", "פוסלים"]) ∧
    (meirPermits r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yohanan-b-gudgada» = true ∧
     inPassage «rabbi-shimon-b-elazar» = true ∧
     (words.drop 24).take 4 = ["חזר", "בו", "רבי", "מאיר"]) ∧
    (meirPermits r ≠ meirPermits (!r)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FlayedAnimalRetraction
