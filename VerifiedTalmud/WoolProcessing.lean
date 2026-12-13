import VerifiedTalmud.Catalog

namespace Talmud.WoolProcessing
open Catalog

/- SOURCE: Bava Kamma 93b:10–13.
MODELING: For washed undyed wool contrast the explanations based on preparation and on bleaching, using the English account of the operation in each case. Test the factors independently. -/

def ravaChange (p : Person) (combed : Prop) := p=rava ∧ combed

def hiyyaChange (p : Person) (sulfur : Prop) := p=«rav-hiyya-b-avin» ∧ sulfur

theorem discriminatingSample (combed : Prop) (sulfur : Prop) : ravaChange rava combed ∧ ¬hiyyaChange «rav-hiyya-b-avin» sulfur ↔ combed ∧ ¬sulfur := by
  unfold ravaChange hiyyaChange at *
  grind

theorem confoundedPractice (combed : Prop) (sulfur : Prop) : (combed ↔ sulfur) → (ravaChange rava combed ↔ hiyyaChange «rav-hiyya-b-avin» sulfur) := by
  unfold ravaChange hiyyaChange at *
  grind

end Talmud.WoolProcessing
