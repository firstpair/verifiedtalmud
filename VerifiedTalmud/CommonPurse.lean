import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 63a:26. Reish Lakish places partnership above a loan and a loan above charity.
MODEL: Represent the comparisons by a strict ordinal ranking, without assigning cardinal values to merit.
-/
namespace Talmud.CommonPurse
open Catalog

def ordering (v : Person) (gift loan share : Nat) :=
  v=«rabbi-shimon-b-lakish» ∧ gift<loan ∧ loan<share

theorem room (g p : Nat) :
    (∃ l, ordering «rabbi-shimon-b-lakish» g l p) ↔ g+2≤p := by
  constructor
  · rintro ⟨l,h⟩; simp [ordering] at h; omega
  · intro h; exact ⟨g+1,by simp [ordering]; omega⟩

theorem forced (g l : Nat) :
    ordering «rabbi-shimon-b-lakish» g l (g+2) ↔ l=g+1 := by
  simp [ordering]; omega

end Talmud.CommonPurse
