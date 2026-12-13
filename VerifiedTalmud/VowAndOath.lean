import VerifiedTalmud.Catalog

namespace Talmud.VowAndOath
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 11:1:3.
MODELING: The husband’s annulment and the elder’s release are different procedures. Combine only their category tests under the two reports. Assume the prerequisites for the relevant procedure, without generalizing to every vow or oath. -/

def scope (p : Person) (oath : Prop) :=
  ¬oath ∨ p=«rabbi-yochanan-b-napacha»
def relief (p : Person) (oath husband elder : Prop) :=
  (husband ∧ scope p oath) ∨ (elder ∧ scope p oath)

theorem split (o h e : Prop) :
    (relief «rabbi-yochanan-b-napacha» o h e ∧ ¬relief «rabbi-shimon-b-lakish» o h e) ↔
    o ∧ (h ∨ e) := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold relief scope
  grind

theorem alternate (p : Person) (o h e : Prop) :
    (relief p o h e ∧ ¬relief p o h False) ↔ e ∧ ¬h ∧ scope p o := by
  unfold relief
  grind

theorem noBypass (h e : Prop) :
    ¬relief «rabbi-shimon-b-lakish» True h e := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [relief,scope,ne]

end Talmud.VowAndOath
