import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Ketubot 4:1:4. Johanan and Resh Lakish disagree on the recipient before maturity. Yudan reports a version distinguishing damage from embarrassment and impairment.
MODEL: track only specified monetary components. A separate fund for the residual amount is not counted as immediate payment.
-/
namespace Talmud.InjuryComponents
open Catalog

def grant (v : Person) (adult : Prop) (damage now : Nat) :=
  (v = «rabbi-yochanan-b-napacha» ∧ ((adult ∧ now=damage) ∨ (¬adult ∧ now=0))) ∨
  (v = «rabbi-shimon-b-lakish» ∧ now=damage)

theorem disputed (adult : Prop) (n a b : Nat)
    (h : grant «rabbi-yochanan-b-napacha» adult n a)
    (k : grant «rabbi-shimon-b-lakish» adult n b) :
    a≤b ∧ (a≠b ↔ ¬adult ∧ n>0) := by
  simp [grant,«rabbi-yochanan-b-napacha»,«rabbi-shimon-b-lakish»] at *
  grind

def variant (v : Person) (d shame impairment held daughter father total : Nat) :=
  v = «rebbi-yudan-the-father-of-rebbi-judah-the-father-of-rebbi-mattaniah» ∧
    daughter=d ∧ father=shame+impairment ∧ total=d+shame+impairment+held

theorem partition (d s p h a b t : Nat)
    (r : variant «rebbi-yudan-the-father-of-rebbi-judah-the-father-of-rebbi-mattaniah»
      d s p h a b t) :
    grant «rabbi-shimon-b-lakish» False d a ∧
      (a=t ↔ s=0 ∧ p=0 ∧ h=0) ∧ t-(a+b)=h := by
  unfold variant at r
  exact ⟨Or.inr ⟨rfl,r.2.1⟩,by omega⟩

end Talmud.InjuryComponents
