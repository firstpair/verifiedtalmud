import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 31b:14. The third flag records whether the verse is read to include gifts, as the objection put to Rav Pappa says it is. Without the inclusion only a sale returns. The objection attributes this narrower reading to the view under discussion. -/
namespace Talmud.JubileeGiftInclusion
open Catalog

def words : List String := ["אמרו", "רבנן", "לרב", "פפא", "ואמר", "לה", "רב", "הונא", "בריה", "דרב", "יהושע", "לרב", "פפא", "והא", "גבי", "יובל", "דכתיב", "תשובו", "לרבות", "את", "המתנה", "ור\"מ", "לא", "קא", "מרבי", "אלא", "הא", "ודאי", "דלא", "כר\"מ:"]

abbrev returns (sale gift includeGift : Bool) := sale || (gift && includeGift)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["לרב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 7).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 21).take 1 = ["ור\"מ"]) else
  if p = «rav-yehoshua-father-of-rav-huna» then decide ((words.drop 8).take 3 = ["בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (i : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «rav-yehoshua-father-of-rav-huna» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 16).take 5 = ["דכתיב", "תשובו", "לרבות", "את", "המתנה"]) ∧
    (returns false true i = true ↔ i = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (s g : Bool) :
    (participant «rabbi-meir» = true ∧
     participant «rav-yehoshua-father-of-rav-huna» = true) ∧
    ((inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 22).take 3 = ["לא", "קא", "מרבי"]) ∧
    (returns s g false = s)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases g <;> decide

end Talmud.JubileeGiftInclusion
