import VerifiedTalmud.Catalog

namespace Talmud.AtonementRefusal
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 8:6:6.
MODELING: Model Zeira’s repentance condition for a prohibition separately from the statement about a positive commandment. Hananiah son of Hillel’s analogy treats refusal as ineffective against the Day. Combine these as independent filters, not a ruling on all atonement. -/

def passes (speaker : Person) (negative repent : Prop) :=
 speaker=«rav-zera» ∧ (negative → repent)
def refusalBlocks (speaker : Person) (day refusal : Prop) :=
 speaker=«rebbi-hananiah-b-rebbi-hillel» ∧ refusal ∧ ¬day

theorem onDay (n r f : Prop) : ¬refusalBlocks «rebbi-hananiah-b-rebbi-hillel» True f ∧ ¬passes «rav-zera» n r ↔ n ∧ ¬r := by
  unfold passes refusalBlocks at *
  grind

theorem gap (n r f : Prop) : passes «rav-zera» n r ∧ refusalBlocks «rebbi-hananiah-b-rebbi-hillel» False f ∧ ¬refusalBlocks «rebbi-hananiah-b-rebbi-hillel» True f ↔ f ∧ (¬n ∨ r) := by
  unfold passes refusalBlocks at *
  grind

end Talmud.AtonementRefusal
