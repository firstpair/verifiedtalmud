import VerifiedTalmud.Catalog
/-! 105b:9. The school of Sheila forbids even the cloth over the head tefillin. The name indexes the school’s eponym. Count loads in sixteenths of the Pumbedita unit. Abaye includes a quarter of a quarter, and the model extends the ban to heavier loads. -/
namespace Talmud.SheilaTefillinBurden
open Catalog

def words : List String := ["משום", "דבי", "שילא", "אמרו", "אפילו", "מטפחת", "שלהן", "אסור", "להניח", "על", "הראש", "שיש", "בו", "תפילין", "וכמה", "אמר", "אביי", "אפילו", "רבעא", "דרבעא", "דפומבדיתא:"]

inductive Load where
  | wrappingCloth
  | measure (sixteenths : Nat)
def forbiddenOverTefillin : Load → Bool
  | .wrappingCloth => true
  | .measure n => decide (1 ≤ n)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-sheila» then decide ((words.drop 1).take 2 = ["דבי", "שילא"]) else
  if p = «abaye» then decide ((words.drop 15).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-sheila» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 4).take 10 = ["אפילו", "מטפחת", "שלהן", "אסור", "להניח", "על", "הראש", "שיש", "בו", "תפילין"]) ∧
    (forbiddenOverTefillin .wrappingCloth = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-sheila» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 17).take 4 = ["אפילו", "רבעא", "דרבעא", "דפומבדיתא:"]) ∧
    (forbiddenOverTefillin (.measure (n+1)) = true) := by
  refine ⟨by decide, ?_⟩
  simp [forbiddenOverTefillin]

end Talmud.SheilaTefillinBurden
