import VerifiedTalmud.Catalog
/-! 11a:7. With plaster absent, compare Rav Yosef’s branch construction with the stone example of the baraita. These are illustrative routes. Vary the finish on the stones. An independently qualifying branch construction is unaffected. -/
namespace Talmud.TwoExamplesOfALaymansRailing
open Catalog

def words : List String := ["גמ׳", "היכי", "דמי", "מעשה", "הדיוט", "רב", "יוסף", "אמר", "בהוצא", "ודפנא", "במתניתא", "תנא", "צר", "בצרור", "ואינו", "טח", "בטיט:"]

abbrev exampleFits (branches stones plaster : Bool) := branches || (stones && !plaster)

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 5).take 2 = ["רב", "יוסף"]) else
  false

theorem textualCase (b s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 5).take 5 = ["רב", "יוסף", "אמר", "בהוצא", "ודפנא"] ∧
     (words.drop 10).take 7 = ["במתניתא", "תנא", "צר", "בצרור", "ואינו", "טח", "בטיט:"]) ∧
    (exampleFits b s false = true ↔ b = true ∨ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

theorem consequence (b s : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 5 = ["צר", "בצרור", "ואינו", "טח", "בטיט:"]) ∧
    (exampleFits b s false ≠ exampleFits b s true ↔ b = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases s <;> decide

end Talmud.TwoExamplesOfALaymansRailing
