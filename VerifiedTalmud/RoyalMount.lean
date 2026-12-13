import VerifiedTalmud.Catalog
/-! SOURCE Sanhedrin 95a:8–9. MODELING Keep Ishbi’s identification of David and Abishai’s inference distinct. The emergency answer is scoped to use of the king’s horse. -/
namespace Talmud.RoyalMount
open Catalog

def recognizes (who king brother : Person) := who = «yishbi» ∧ king = «king-david» ∧ brother = «goliath»
def leave (rider king : Person) (danger : Prop) := rider = «avishai» ∧ king = «king-david» ∧ danger
theorem emergency (k : Person) (d : Prop) (h : recognizes «yishbi» k «goliath») :
    leave «avishai» k d ↔ d := by simp [leave,h.2.1]
theorem ordinary (k : Person) : ¬ leave «avishai» k False := fun h => h.2.2
theorem noShortcut (k : Person) (h : recognizes «yishbi» k «goliath») :
    (∃ d : Prop, leave «avishai» k d) ∧ (∃ d : Prop, ¬leave «avishai» k d) :=
  ⟨⟨True,(emergency k True h).mpr trivial⟩,⟨False,ordinary k⟩⟩

end Talmud.RoyalMount
