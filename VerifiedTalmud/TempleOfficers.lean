import VerifiedTalmud.Catalog

namespace Talmud.TempleOfficers
open Catalog
set_option autoImplicit false

/-! The catalog names are labels. Interpret them in a domain of
referents before applying the Mishnah's local identification. -/
def identifies {α : Type} (who : Person → α) :=
  who «petachiah» = who «mordekhai»

theorem transport {α : Type} (who : Person → α) (h : identifies who) (skill : α → Prop) :
    skill (who «petachiah») ↔ skill (who «mordekhai») := by
  rw [show who «petachiah» = who «mordekhai» from h]

theorem no_injection {α : Type} (who : Person → α) (h : identifies who) :
    ¬ (∀ x y, who x = who y → x = y) := by
  exact fun inj => (by decide : «petachiah» ≠ «mordekhai») (inj _ _ h)

def speakers (third : Person) :=
  [«shimon-b-azzai», «shimon-b-zoma», third, «rebbi-eleazar-b-matthias»]

def qualifies (understand : Prop) (n : Nat) := understand ∧ 2 ≤ n

theorem distinct_roster (b : Person) :
    (speakers b).Nodup ↔ b ≠ «shimon-b-azzai» ∧ b ≠ «shimon-b-zoma» ∧
      b ≠ «rebbi-eleazar-b-matthias» := by
  have h : «shimon-b-azzai» ≠ «shimon-b-zoma» := by decide
  have i : «shimon-b-azzai» ≠ «rebbi-eleazar-b-matthias» := by decide
  have j : «shimon-b-zoma» ≠ «rebbi-eleazar-b-matthias» := by decide
  simp [speakers,h,i,j]
  grind

theorem margin (b : Person) (k : Nat) (u : Prop) :
    qualifies u ((speakers b).length - k) ↔ u ∧ k ≤ 2 := by
  simp [qualifies,speakers]
  <;> omega

def candidates (x y : String) (p : String × String) :=
  p = (x,y) ∨ p = (y,x)

theorem order_matters (x y : String) :
    (∀ p q, candidates x y p → candidates x y q → p = q) ↔ x = y := by
  constructor
  · intro h
    exact congrArg Prod.fst (h _ _ (Or.inl rfl) (Or.inr rfl))
  · rintro rfl p q hp hq
    simp [candidates] at hp hq
    exact hp.trans hq.symm

end Talmud.TempleOfficers
