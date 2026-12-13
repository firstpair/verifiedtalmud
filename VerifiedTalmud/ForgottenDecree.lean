import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 1:4:16. Zeira bar Abinna reports an earlier decree. Levi's account allows a forgotten rule to be reestablished.
MODEL: Three ordered moments measured in abstract slots. No dates assigned.
-/
namespace Talmud.ForgottenDecree
open Catalog

def early (v : Person) (a b : Nat) :=
  v = «rebbi-zeira-b-abinna» ∧ a < b
def recovery (v : Person) (a f b : Nat) :=
  v = «rabbi-levi» ∧ a < f ∧ f < b

theorem room (a b : Nat) :
    (∃ f, recovery «rabbi-levi» a f b) ↔ early «rebbi-zeira-b-abinna» a b ∧ a+2 ≤ b := by
  simp [early,recovery]
  constructor
  · rintro ⟨f,p,q⟩; omega
  · intro h; exact ⟨a+1, by omega, by omega⟩

theorem uniqueGap (a b : Nat) :
    (∃ f, recovery «rabbi-levi» a f b ∧ ∀ y, recovery «rabbi-levi» a y b → y=f) ↔ b = a+2 := by
  constructor
  · rintro ⟨f,h,u⟩
    simp [recovery] at h u
    have p := u (a+1) (by omega) (by omega)
    have q := u (b-1) (by omega) (by omega)
    omega
  · intro h
    refine ⟨a+1, by simp [recovery]; omega, ?_⟩
    intro y hy
    simp [recovery] at hy
    omega

end Talmud.ForgottenDecree
