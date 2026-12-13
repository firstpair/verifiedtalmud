import VerifiedTalmud.Catalog

namespace Talmud.CourtChoice
open Catalog

/- SOURCE: Jerusalem Sanhedrin 3:1:1–2. After the parties have
each selected one judge, who selects the third? Model joint
choice as acceptance by both selectors. Authorization to choose
is distinct from whether both pairs would choose the same judge. -/
structure Ballots (α : Type) where
  left : α → Prop
  right : α → Prop
  first : α → Prop
  second : α → Prop

def eligible {α : Type} (v : Option Person) (b : Ballots α) (c : α) :=
  (v = some «rabbi-meir» ∧ b.left c ∧ b.right c) ∨
  (v = none ∧ b.first c ∧ b.second c)

theorem inclusion {α : Type} (b : Ballots α) (f : ∀ c, b.left c → b.first c)
    (g : ∀ c, b.right c → b.second c) (c : α)
    (h : eligible (some «rabbi-meir») b c) : eligible none b c := by
  simp [eligible] at h ⊢
  exact ⟨f c h.1,g c h.2⟩

theorem shared_selection {α : Type} (b : Ballots α) :
    (∃ c, eligible (some «rabbi-meir») b c ∧ eligible none b c) ↔
      ∃ c, b.left c ∧ b.right c ∧ b.first c ∧ b.second c := by
  simp [eligible,and_assoc]

theorem separate_choices :
    ∃ b : Ballots Bool, (∃ c, eligible (some «rabbi-meir») b c) ∧
      (∃ c, eligible none b c) ∧ ¬ ∃ c, eligible (some «rabbi-meir») b c ∧ eligible none b c := by
  refine ⟨⟨fun c => c = false,fun _ => True,fun c => c = true,fun _ => True⟩,?_⟩
  simp [eligible]

/- SOURCE: 3:2:1–2, 3:3:1–2. Compare the proposed scopes of
the challenge to the opponent's selection. Separate these
from the Sages' proof of kinship or ineligibility. For witness
sets restrict to the comparison with replacements, then record
Yohanan's express exception for the only available witnesses. -/
inductive Forum where | syrian | torah
  deriving DecidableEq
open Forum

def judgeScope (via : Person) (f : Forum) (own : Prop) :=
  ¬ own ∧ ((via = «rabbi-shimon-b-lakish» ∧ f = syrian) ∨ via = «rabbi-yochanan-b-napacha»)

theorem forum_difference (f : Forum) (own : Prop) :
    (judgeScope «rabbi-yochanan-b-napacha» f own ∧
      ¬ judgeScope «rabbi-shimon-b-lakish» f own) ↔ ¬ own ∧ f = torah := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  cases f <;> simp [judgeScope,ne,Ne.symm ne] <;> grind

def witnessScope (via : Person) (n : Nat) (alternatives : Prop) :=
  (via = «rabbi-shimon-b-lakish» ∧ n = 1) ∨
  (via = «rabbi-yochanan-b-napacha» ∧ 0 < n ∧ alternatives)

theorem plural (n : Nat) (h : 2 ≤ n) (a : Prop) :
    (witnessScope «rabbi-yochanan-b-napacha» n a ∧
      ¬ witnessScope «rabbi-shimon-b-lakish» n a) ↔ a := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [witnessScope,ne,Ne.symm ne]
  grind

theorem independent_axes (f : Forum) (n : Nat) (hn : 0 < n) :
    ((judgeScope «rabbi-shimon-b-lakish» f False ↔
        judgeScope «rabbi-yochanan-b-napacha» f False) ∧
      (witnessScope «rabbi-shimon-b-lakish» n True ↔
        witnessScope «rabbi-yochanan-b-napacha» n True)) ↔
      f = syrian ∧ n = 1 := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [judgeScope,witnessScope,ne,Ne.symm ne,hn]

end Talmud.CourtChoice
