import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bikkurim 2:4:1–5.
MODEL: 'early' and 'late' describe belonging to the exceptional year at
budding and harvest. Test the proposed mixed rule before the later vote.
-/

namespace Talmud.CitronSeasons
open Catalog

abbrev tree (teacher : Person) (early late : Bool) : Prop :=
  teacher = «rabbi-eliezer-b-hyrcanus» ∧ early = true ∨
  teacher = «rabban-gamliel» ∧ late = true

theorem different (a b : Bool) :
    (¬ (tree «rabbi-eliezer-b-hyrcanus» a b ↔ tree «rabban-gamliel» a b)) ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- Ownerless as a tree, tithable by the vegetable test. -/
theorem conflict (bud harvest : Bool) :
    (bud = true ∧ ¬ tree «rabban-gamliel» bud harvest) ↔
    bud = true ∧ harvest = false := by
  cases bud <;> cases harvest <;> decide

theorem uniformRule (bud harvest : Bool) :
    ¬ (harvest = true ∧ ¬ tree «rabban-gamliel» bud harvest) := by
  cases bud <;> cases harvest <;> decide

/-- Model the year two to three example by its two distinct demands. -/
def satisfied (teacher : Person) (redeem give : Bool) : Prop :=
  (teacher = «rabbi-eliezer-b-hyrcanus» ∧ redeem = true) ∨
  (teacher = «rabban-gamliel» ∧ give = true)

def practice (actor interpreter : Person) (redeem give : Bool) : Prop :=
  actor = «rabbi-akiva» ∧ interpreter = «rebbi-yose-b-rebbu-abun» ∧ redeem ∧ give

theorem uniqueResponse (r g : Bool) :
    practice «rabbi-akiva» «rebbi-yose-b-rebbu-abun» r g ↔
    satisfied «rabbi-eliezer-b-hyrcanus» r g ∧ satisfied «rabban-gamliel» r g := by
  cases r <;> cases g <;> unfold practice satisfied <;> decide

theorem twoDistinct (r g : Bool) (h : practice «rabbi-akiva» «rebbi-yose-b-rebbu-abun» r g) :
    ¬ satisfied «rabbi-eliezer-b-hyrcanus» (!r) g ∧
    ¬ satisfied «rabban-gamliel» r (!g) := by
  rcases h with ⟨_,_,rfl,rfl⟩
  unfold satisfied
  decide

end Talmud.CitronSeasons
