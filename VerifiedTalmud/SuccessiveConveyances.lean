import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 152b:4–5. Compare two successive written grants. Both or neither have an additional act of conveyance. -/
namespace Talmud.SuccessiveConveyances
open Catalog

def award (p : Person) (possess : Bool) (first second : Nat) :=
  if p = «rav» ∧ possess then first else second
def attribution4 : List String := ["פשיטא", "כתב", "לזה", "וכתב", "לזה", "היינו", "דכי", "אתא", "רב", "דימי", "אמר", "דייתיקי", "מבטלת", "דייתיקי", "כתב", "וזיכה", "לזה", "כתב", "וזיכה", "לזה", "רב", "אמר", "ראשון", "קנה", "ושמואל", "אמר", "שני", "קנה"]

def participant (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((attribution4.drop 8).take 2 = ["רב", "דימי"]) else
  false

theorem divide (a b : Nat) (k : Bool) :
    (participant «rav-dimi» = true) ∧
    (award «rav» k a b ≠ award «shmuel-(amora)» k a b ↔ k = true ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  cases k <;> simp [award,h]
theorem reverse (a b : Nat) : (participant «rav-dimi» = true) ∧
    (award «rav» true a b = award «shmuel-(amora)» true b a) := by
  refine ⟨by decide, ?_⟩
  have h : «shmuel-(amora)» ≠ «rav» := by decide
  simp [award,h]

end Talmud.SuccessiveConveyances
