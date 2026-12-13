import VerifiedTalmud.Catalog

namespace Talmud.SafraDocuments
open Catalog

/- SOURCE: Bava Batra 169a:3–6.
MODELING: Read Nahman’s document rules as three necessary certificates along a completed collection chain. Assume the certificates are truthful. Safra’s alternative ancestral claim does not presuppose these particular documents. -/

def valid (p : Person) (note order authority : Prop) := p=«rav-nachman-b-yaakov» ∧ note ∧ order ∧ authority
def possible (p : Person) (ancestral originalIntact : Prop) := p=«rav-safra» ∧ (ancestral ∨ originalIntact)

theorem filter (a n o t : Prop) (h : valid «rav-nachman-b-yaakov» n o t) : possible «rav-safra» a (¬n) ↔ a := by
  unfold valid possible at *
  grind

theorem missing : (∃ n : Prop, ¬valid «rav-nachman-b-yaakov» n True True ∧ possible «rav-safra» False (¬n)) ∧ ¬possible «rav-safra» False (¬True) := by
  unfold valid possible
  exact ⟨⟨False,by grind⟩, by grind⟩

end Talmud.SafraDocuments
