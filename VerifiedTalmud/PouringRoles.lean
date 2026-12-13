import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Avodah Zarah 5:10:4. Two independent questions about a wineskin. With a
Jewish pourer the dispute is carried over from the funnel. With a Jewish
holder Samuel objects that the other party might become the sole pourer.
MODEL: possible stages, quantified without assigning probabilities.
-/

namespace Talmud.PouringRoles
open Catalog

def permitsWhenHeld (sage : Person) (jewishPours : Prop) :=
  sage = «rabbi-ammi» ∧ jewishPours

def transfer (reporter : Person) (funnel skin : Prop) :=
  reporter = «rabbi-yirmeyah» ∧ (funnel ↔ skin)

theorem transferredDisagreement (assi : Person) (other : assi ≠ «rabbi-ammi»)
    (skin : Person → Prop)
    (t : ∀ judge, judge = «rabbi-ammi» ∨ judge = assi →
      transfer «rabbi-yirmeyah» (permitsWhenHeld judge True) (skin judge)) :
    skin «rabbi-ammi» ∧ ¬skin assi ∧ ¬∃ p : Prop, ∀ judge, judge = «rabbi-ammi» ∨ judge = assi → (skin judge ↔ p) := by
  have yes := (t «rabbi-ammi» (Or.inl rfl)).2.mp ⟨rfl, trivial⟩
  have no : ¬skin assi := fun h => other ((t assi (Or.inr rfl)).2.mpr h).1
  refine ⟨yes, no, ?_⟩
  rintro ⟨p, same⟩
  exact no ((same assi (Or.inr rfl)).mpr ((same «rabbi-ammi» (Or.inl rfl)).mp yes))

def risk (sage : Person) (grip : Nat → Nat) (steps : Nat) : Prop :=
  sage = «rebbi-samuel» ∧ ∃ i < steps, grip i = 0

theorem noRisk (g : Nat → Nat) (n : Nat) :
    ¬risk «rebbi-samuel» g n ↔ ∀ i < n, 0 < g i := by
  simp [risk, Nat.pos_iff_ne_zero]

theorem firstLoss (g : Nat → Nat) (n : Nat)
    (h : ¬risk «rebbi-samuel» g n) :
    risk «rebbi-samuel» g (n + 1) ↔ g n = 0 := by
  constructor
  · rintro ⟨_, i, hi, hg⟩
    have : ¬i < n := fun lt => h ⟨rfl, i, lt, hg⟩
    rwa [show n = i by omega]
  · exact fun hz => ⟨rfl, n, Nat.lt_succ_self _, hz⟩

theorem equalTotals :
    ∃ g h : Nat → Nat, g 0 + g 1 = h 0 + h 1 ∧
      risk «rebbi-samuel» g 2 ∧ ¬risk «rebbi-samuel» h 2 := by
  exact ⟨fun i => i*2, fun _ => 1, rfl, ⟨rfl, 0, by decide, rfl⟩,
    fun ⟨_, _, _, bad⟩ => Nat.one_ne_zero bad⟩

end Talmud.PouringRoles
