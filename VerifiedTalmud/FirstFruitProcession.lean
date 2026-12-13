import VerifiedTalmud.Catalog

namespace Talmud.FirstFruitProcession
open Catalog
set_option autoImplicit false

/-! SOURCE: Jerusalem Talmud Bikkurim 3:1 and 3:3.
At designation use implications only. The discussion does not say
that naming by itself suffices for every subsequent consequence. -/

structure Fruit where
  before : Prop
  pickedName : Prop
  holy : Prop
  affectsMixture : Prop
  fifth : Prop

def rule (p : Person) (f : Fruit) : Prop :=
  p = «shimon-bar-yochai» ∧
  (¬ f.pickedName → ¬ f.holy ∧ ¬ f.affectsMixture ∧ ¬ f.fifth)

theorem evidence_of_naming (f : Fruit) (h : rule «shimon-bar-yochai» f)
    (e : f.holy ∨ f.affectsMixture ∨ f.fifth) : f.pickedName := by
  unfold rule at h
  grind

theorem declarations_alone :
    (∃ f, rule «shimon-bar-yochai» f ∧ f.before ∧ ¬ f.holy) ∧
    (∃ f, rule «shimon-bar-yochai» f ∧ f.before ∧ f.pickedName ∧ ¬ f.fifth) := by
  exact ⟨⟨⟨True,False,False,False,False⟩,by simp [rule]⟩,
    ⟨⟨True,True,True,False,False⟩,by simp [rule]⟩⟩

/-! SOURCE: 3:3:8–9. Count opportunities for one elder and one
person in a day, each otherwise eligible. -/
def due (p : Person) (n : Nat) : Nat :=
  min n (if p = «rabbi-yochanan-b-napacha» then 2
         else if p = «rabbi-elazar-b-pedat» then 1 else 0)

theorem extra_rising (n : Nat) :
    due «rabbi-yochanan-b-napacha» n =
      due «rabbi-elazar-b-pedat» n + (if 2 ≤ n then 1 else 0) := by
  simp [due, «rabbi-yochanan-b-napacha», «rabbi-elazar-b-pedat»]
  split <;> omega

theorem daily_reset (a b : Nat) :
    (due «rabbi-elazar-b-pedat» a + due «rabbi-elazar-b-pedat» b >
     due «rabbi-elazar-b-pedat» (a+b)) ↔ 0 < a ∧ 0 < b := by
  simp [due, «rabbi-yochanan-b-napacha», «rabbi-elazar-b-pedat»]
  omega

inductive Rank where
  | elder | highPriest

def standing (reporter source : Person) (r : Rank) (visible passed : Prop) (d : Nat) : Prop :=
  reporter = «rebbi-hananiah-b-rebbi-abbahu» ∧ source = «rebbi-eudaimon-from-haifa» ∧
    visible ∧ match r with
    | .elder => ¬ passed ∧ d ≤ 4
    | .highPriest => True

theorem different_durations (v p : Prop) (d : Nat) :
    (standing «rebbi-hananiah-b-rebbi-abbahu» «rebbi-eudaimon-from-haifa» .highPriest v p d ∧
     ¬ standing «rebbi-hananiah-b-rebbi-abbahu» «rebbi-eudaimon-from-haifa» .elder v p d) ↔
    v ∧ (p ∨ 4 < d) := by
  simp [standing]
  grind

theorem distance_inadequate :
    ¬ ∃ f : Nat → Prop, ∀ p d,
      standing «rebbi-hananiah-b-rebbi-abbahu» «rebbi-eudaimon-from-haifa» .elder True p d ↔ f d := by
  rintro ⟨f,h⟩
  have a := h False 2
  have b := h True 2
  simp [standing] at a b
  exact b a

/-! DISPUTE: 3:3:19. A condition on an appointment is distinct
from the later performance of that condition. -/
inductive Place where
  | gaza | tyre | rome
  deriving DecidableEq

def report (candidate : Person) (site : Place) (stipulated : Prop) : Prop :=
  stipulated ∧
  ((candidate = «rabbi-yitzhak-b-nahman» ∧ site = .gaza) ∨
   (candidate = «rebbi-zemina» ∧ site = .tyre) ∨
   (candidate = «rebbi-judah-b-titus» ∧ site = .rome))

def passes (p : Option Person) (abroad condition : Prop) : Prop :=
  ¬ abroad ∨ (p = none ∧ condition)

theorem reported_exception (p : Person) (s : Place) (c : Prop) (h : report p s c) :
    (p = «rabbi-yitzhak-b-nahman» ∨ p = «rebbi-zemina» ∨ p = «rebbi-judah-b-titus») ∧
     passes none True c ∧ ¬ passes (some «rabbi-simon») True c := by
  refine ⟨?_, .inr ⟨rfl,h.1⟩, by simp [passes]⟩
  rcases h.2 with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> simp [e]

theorem site_identifies (s : Place) (p q : Person) (c d : Prop)
    (a : report p s c) (b : report q s d) :
    p = q ∧ (s = .gaza → p = «rabbi-yitzhak-b-nahman») ∧
    (s = .tyre → p = «rebbi-zemina») ∧ (s = .rome → p = «rebbi-judah-b-titus») := by
  unfold report at *
  grind

theorem policy_gap (abroad condition : Prop) :
    (passes none abroad condition ∧ ¬ passes (some «rabbi-simon») abroad condition) ↔
    abroad ∧ condition := by
  simp [passes]
  grind

/-! 3:5:1–2. Compare the two explanations only on Ammon and Moab,
where both explicitly state an answer. -/
inductive Account where
  | yose | mana

def amMo (a : Account) (p : Person) : Prop :=
  a = .yose ∧ p = «rabbi-shimon-b-nannas»

theorem account_sensitive (p : Person)
    (named : p = «rabbi-shimon-b-nannas» ∨ p = «rabbi-akiva») :
    ((amMo .yose p ↔ amMo .mana p) ↔ p = «rabbi-akiva») := by
  rcases named with rfl | rfl <;> simp [amMo,«rabbi-shimon-b-nannas»,«rabbi-akiva»]

end Talmud.FirstFruitProcession
