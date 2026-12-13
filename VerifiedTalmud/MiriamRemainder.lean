import VerifiedTalmud.Catalog

namespace Talmud.MiriamRemainder
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 6:11:1.
MODELING: The report about Miriam of Tarmod has one completed part. Compare restarting with carrying forward completed parts. Generalize to counts of comparable parts solely to quantify the difference. No timing of purification is inferred. -/

def pending (speaker : Option Person) (total done : Nat) :=
  if speaker=some Person.eliezer then total else total-done
def exampleCase (subject : Person) (n d : Nat) :=
  subject=«miriam-of-tarmod» ∧ d=1 ∧ d≤n

theorem credit (n d : Nat) (h : d≤n) :
    pending (some Person.eliezer) n d = pending none n d + d := by
  simp [pending]
  omega

theorem miriam (n d : Nat) (h : exampleCase «miriam-of-tarmod» n d) :
    pending (some Person.eliezer) n d = pending none n d + 1 := by
  have z := credit n d h.2.2
  rw [z,h.2.1]

theorem identifies (n d : Nat) (h : d≤n) :
    exampleCase «miriam-of-tarmod» n d ↔ pending (some Person.eliezer) n d = pending none n d + 1 := by
  rw [credit n d h]
  simp [exampleCase,h]

end Talmud.MiriamRemainder
