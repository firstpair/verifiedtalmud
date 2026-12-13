import VerifiedTalmud.Catalog
/-! Jerusalem Chagigah 1:2:4. Rabbi Crispus reports two positions
without assignment. Model Rabbi Zeira's proposed inference separately.
The rule relating the two issues is a premise, not a logical necessity. -/
namespace Talmud.FestivalAdditions
open Catalog

def adds (p : Person) (coins : Bool) :=
  (p = «rabbi-yochanan-b-napacha» ∧ coins = true) ∨
  (p = «rabbi-shimon-b-lakish» ∧ coins = false)

def report (p : Person) (a b : Prop) := p = «rebbi-crispus» ∧ (a ↔ ¬ b)
def bridge (p sage : Person) (push : Prop) := p = «rav-zera» ∧ (push ↔ adds sage true)

theorem alternatives (a b : Prop) :
    report «rebbi-crispus» a b ↔ (a ∧ ¬ b) ∨ (¬ a ∧ b) := by
  simp [report]; grind

theorem missing : report «rebbi-crispus» True False ∧ report «rebbi-crispus» False True := by
  simp [report]

theorem supplements (c : Bool) :
    adds «rabbi-yochanan-b-napacha» c ↔ ¬ adds «rabbi-shimon-b-lakish» c := by
  simp [adds,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

theorem identify (a b : Prop) :
    (bridge «rav-zera» «rabbi-yochanan-b-napacha» a ∧
     bridge «rav-zera» «rabbi-shimon-b-lakish» b) ↔ a ∧ ¬ b := by
  simp [bridge,adds,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]

theorem one_side (a b : Prop) (h : report «rebbi-crispus» a b) :
    bridge «rav-zera» «rabbi-yochanan-b-napacha» a ↔
    bridge «rav-zera» «rabbi-shimon-b-lakish» b := by
  rw [alternatives] at h
  simp [bridge,adds,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»]; grind

def perAnimal (p : Person) (x y : Nat) :=
  p = «rabbi-yochanan-b-napacha» ∧ 2 ≤ x ∧ 2 ≤ y

theorem deficit (x y : Nat) (h : 2 ≤ x+y) :
    ¬ perAnimal «rabbi-yochanan-b-napacha» x y ↔ (x < 2 ∨ y < 2) ∧ (1 ≤ x ∨ 1 ≤ y) := by
  simp [perAnimal]; omega

theorem smallest (n : Nat) :
    (∃ x y, x+y = n ∧ perAnimal «rabbi-yochanan-b-napacha» x y) ↔ 4 ≤ n := by
  simp [perAnimal]
  constructor
  · rintro ⟨x,y,h⟩; omega
  · intro h; exact ⟨2,n-2,by omega⟩

theorem unlimited (n : Nat) :
    ∃ x y, n ≤ x+y ∧ 0 < x ∧ 0 < y ∧ ¬ perAnimal «rabbi-yochanan-b-napacha» x y :=
  ⟨1,n+1,by simp [perAnimal]; omega⟩
end Talmud.FestivalAdditions
