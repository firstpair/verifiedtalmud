import VerifiedTalmud.Catalog
/-! 102b:7. Test for a sandal of the precise kind described in the question, with a leather body and hair straps. In the reported distinction a leather body remains a sandal, while the all-hair object is called by another name. Changing the body alone separates them. The two cases have identical straps and different classifications. A classifier taking only the strap material cannot match even this pair. -/
namespace Talmud.ElazarAndTheTwoMaterialsOfTheSandal
open Catalog

def words : List String := ["בעא", "מיניה", "רבי", "אלעזר", "מרב", "הוא", "של", "עור", "ותריסיותיו", "של", "שער", "מהו", "אמר", "ליה", "מי", "לא", "קרינן", "ביה", "ואנעלך", "תחש", "אי", "הכי", "כולו", "של", "שער", "נמי", "ההוא", "קרקא", "מקרי"]

def treatedAsSandal (bodyLeather strapsHair : Bool) := bodyLeather && strapsHair

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 2).take 2 = ["רבי", "אלעזר"]) else
  if p = «rav» then decide ((words.drop 4).take 1 = ["מרב"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 6 = ["הוא", "של", "עור", "ותריסיותיו", "של", "שער"] ∧
     (words.drop 20).take 6 = ["אי", "הכי", "כולו", "של", "שער", "נמי"] ∧
     (words.drop 26).take 3 = ["ההוא", "קרקא", "מקרי"]) ∧
    ((treatedAsSandal b true ≠ treatedAsSandal false true) ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav» = true ∧
     (words.drop 8).take 3 = ["ותריסיותיו", "של", "שער"] ∧
     (words.drop 22).take 4 = ["כולו", "של", "שער", "נמי"] ∧
     (words.drop 26).take 3 = ["ההוא", "קרקא", "מקרי"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ b, f true = treatedAsSandal b true) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true).symm.trans (h false); contradiction

end Talmud.ElazarAndTheTwoMaterialsOfTheSandal
