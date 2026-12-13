import VerifiedTalmud.Catalog

namespace Talmud.TradeExemption
open Catalog

/- SOURCE: Jerusalem Peah 1:5:5–6. A first week for a priest who
is a butcher. The grocer is disputed. Hanan's transmission is
named, but the name after "in the name of" varies in the witnesses.
Use neither side of that variation. -/

inductive Trade where | butcher | grocer deriving DecidableEq
abbrev Policy := Trade → Nat → Prop

-- Day zero is the first day. Model the stated week in isolation.
def report (via : Person) (rule : Policy) :=
  via = «rebbi-hanan-the-father-of-rebbi-simeon» ∧
  ∀ d, rule .butcher d ↔ d < 7

def equalWeek (r : Policy) := ∀ d, r .grocer d ↔ r .butcher d
def noGrocerWeek (r : Policy) := ∀ d, ¬ r .grocer d

theorem firstWeekAlone (r s : Policy)
    (hr : report «rebbi-hanan-the-father-of-rebbi-simeon» r)
    (hs : report «rebbi-hanan-the-father-of-rebbi-simeon» s)
    (a : equalWeek r) (b : noGrocerWeek s) (t : Trade) (d : Nat) :
    (¬ (r t d ↔ s t d)) ↔ t = .grocer ∧ d < 7 := by
  cases t with
  | butcher => simp [hr.2,hs.2]
  | grocer => simp [a d,b d,hr.2]

theorem uniformFineFails (r : Policy)
    (h : report «rebbi-hanan-the-father-of-rebbi-simeon» r) :
    ¬ ∀ t d, ¬ r t d := by
  exact fun k => k .butcher 0 ((h.2 0).mpr (by decide))

theorem bothExtensions :
    ∃ r s, report «rebbi-hanan-the-father-of-rebbi-simeon» r ∧
      report «rebbi-hanan-the-father-of-rebbi-simeon» s ∧ equalWeek r ∧ noGrocerWeek s := by
  exact ⟨fun _ d => d < 7,fun t d => t = .butcher ∧ d < 7,
    ⟨rfl,fun _ => Iff.rfl⟩,⟨rfl,fun _ => by simp⟩,fun _ => Iff.rfl,fun _ h => by cases h.1⟩

def byRisk (risk : Trade → Prop) : Policy := fun t d => d < 7 ∧ ¬ risk t

theorem riskExplanation (risk : Trade → Prop) :
    (report «rebbi-hanan-the-father-of-rebbi-simeon» (byRisk risk) ∧
      noGrocerWeek (byRisk risk)) ↔ ¬ risk .butcher ∧ risk .grocer := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨((h.2 0).mpr (by decide)).2,Classical.byContradiction
      (fun n => k 0 ⟨by decide,n⟩)⟩
  · rintro ⟨a,b⟩
    simp [report,noGrocerWeek,byRisk,a,b]


end Talmud.TradeExemption
