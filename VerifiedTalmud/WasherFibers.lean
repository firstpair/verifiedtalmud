import VerifiedTalmud.Catalog

namespace Talmud.WasherFibers
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 10:10:1–2.
MODELING: Single-source appearance in the story is modeled by a single observed wool type. Actual ownership is independent. For the ordinary thread allowance use three plus any excess, not a forfeiture of all at four. -/

def share (contrast : Bool) (threads : Nat) :=
  if contrast then threads else min threads 3

theorem allowance (n : Nat) :
    share false n < share true n ↔ 3 < n := by
  simp [share]
  omega

def tunic (owner : Person) (kind : Nat → Nat) :=
  owner = «abba-oshaia-from-tireh» ∧ ∀ i j, kind i = kind j

theorem exclusion {kind}
    (h : tunic «abba-oshaia-from-tireh» kind) {x y i j : Nat}
    (a : kind i = x) (b : kind j = y) : x = y := by
  exact a.symm.trans ((h.2 i j).trans b)

theorem noProvenance :
    ∃ (source kind : Nat → Nat), tunic «abba-oshaia-from-tireh» (fun i => kind (source i)) ∧
      source 0 ≠ source 1 := by
  exact ⟨id,fun _ => 0,⟨rfl,fun _ _ => rfl⟩,by decide⟩

theorem extraAssumption (source kind : Nat → Nat)
    (unique : ∀ i j, kind i = kind j → i = j)
    (h : tunic «abba-oshaia-from-tireh» (fun i => kind (source i))) :
    ∀ i j, source i = source j := by
  exact fun i j => unique _ _ (h.2 i j)

end Talmud.WasherFibers
