import VerifiedTalmud.Catalog

namespace Talmud.SabbathBaskets
open Catalog

/- SOURCE: Jerusalem Maasrot 4:2:1–3. Zeira asks whether a child
covering a basket should be subject to the same market-opening
condition as an adult. Keep this question distinct from the Sabbath
case and the warm and cold drinks dispute. No identification between
the two catalog entries for Hamnuna or for Eleazar ben Zadok. -/

def covered (cover now : Nat) := cover ≤ now

def challenge (asker : Person) (cover openTime now : Nat) :=
  asker = «rav-zera» ∧ covered cover now ∧ openTime ≤ now

theorem interval (c o t : Nat) :
    (covered c t ∧ ¬ challenge «rav-zera» c o t) ↔ c ≤ t ∧ t < o := by
  unfold challenge covered
  grind

theorem coincident (c o : Nat) (h : c ≤ o) :
    (∀ t, covered c t ↔ challenge «rav-zera» c o t) ↔ c = o := by
  simp only [covered,challenge,eq_self,true_and]
  constructor
  · intro law
    have := law c
    omega
  · rintro rfl t
    simp

-- Only one way for the act itself to demonstrate purpose, with a
-- variable near-sunset interval. No fixed number of minutes is given.
def evidence (via : Person) (pick sunset margin : Nat) :=
  via = «rav-zera» ∧ pick ≤ sunset ∧ sunset ≤ pick + margin

def eve (via : Person) (pick sunset now : Nat) :=
  via = «rabbi-yonah» ∧ pick ≤ now ∧ now < sunset

theorem lastOpportunity (p s m : Nat) (h : evidence «rav-zera» p s m) :
    (∃ t, eve «rabbi-yonah» p s t) ↔ p ≠ s := by
  simp only [evidence,eve,eq_self,true_and] at *
  constructor
  · rintro ⟨t,h₁,h₂⟩
    omega
  · intro hp
    exact ⟨p,Nat.le_refl _,by omega⟩

theorem bounded (p s m t : Nat) (h : evidence «rav-zera» p s m)
    (snack : eve «rabbi-yonah» p s t) : 0 < s - t ∧ s - t ≤ m := by
  unfold evidence at h
  unfold eve at snack
  omega

theorem afterSunset (p s t : Nat) (pastSunset : s ≤ t) :
    ¬ eve «rabbi-yonah» p s t := by
  intro h
  exact Nat.not_lt_of_ge pastSunset h.2.2

end Talmud.SabbathBaskets
