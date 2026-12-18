import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.BathHalfway
open Catalog

/- SOURCE: Yevamot 82b:4–5.
MODELING: The two readings of Yohanan are compared by counting units displaced against initial volume in the argument. No physical mixing law is assumed. -/

def gap (p : Person) (total : Nat) (out : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (¬total<2*out ∧ ¬out<(total-out))

def report := [«rav-yehudah-b-sheila»,«rabbi-assi»,«rabbi-yochanan-b-napacha»]

theorem criterion (total : Nat) (out : Nat) (h : total=40) : (report = [«rav-yehudah-b-sheila»,«rabbi-assi»,«rabbi-yochanan-b-napacha»] ∧ report.Nodup) ∧
    (gap «rabbi-yochanan-b-napacha» total out ↔ out=20) := by
  refine ⟨by decide, ?_⟩
  unfold gap at *
  grind

theorem consequence (total : Nat) (out : Nat) (h : gap «rabbi-yochanan-b-napacha» total out) : total%2=0 ∧ total-out=out := by
  unfold gap at *
  grind

end Talmud.BathHalfway
