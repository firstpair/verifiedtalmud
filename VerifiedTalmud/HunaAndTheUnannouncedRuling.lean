import VerifiedTalmud.Catalog
/-! 7a:4. Separate acceptance from the permission to instruct. Under this distinction an accepted rule with no corresponding instruction requires withholding. A withheld instruction and a rejected rule can have the same outward result. There is no general way to recover acceptance from that result. -/
namespace Talmud.HunaAndTheUnannouncedRuling
open Catalog

def words : List String := ["אמר", "ר\"נ", "בר", "יצחק", "כוליה", "כרב", "עבדוה", "דאמר", "רב", "הונא", "אמר", "רב", "הלכה", "ואין", "מורין", "כן"]

def outward (law withheld : Bool) := law && !withheld

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 8).take 2 = ["רב", "הונא"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["אמר", "רב", "הלכה"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 1).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase (l w : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 4).take 3 = ["כוליה", "כרב", "עבדוה"] ∧
     (words.drop 12).take 4 = ["הלכה", "ואין", "מורין", "כן"]) ∧
    ((l = true ∧ outward l w = false) ↔ l = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 7).take 5 = ["דאמר", "רב", "הונא", "אמר", "רב"] ∧
     (words.drop 13).take 3 = ["ואין", "מורין", "כן"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ l w, f (outward l w) = l) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true true).symm.trans (h false false); contradiction

end Talmud.HunaAndTheUnannouncedRuling
