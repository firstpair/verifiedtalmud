import VerifiedTalmud.Catalog

/-!
# Jerusalem Sanhedrin 1:2. Intercalation and the assembly in the diaspora

SOURCE: 1:2:17–18,32–34. Keep grounds, venue and calendar expertise
separate. A decision passing one test need not pass all the others.
MODELING: Validity means surviving the particular objection at issue.
Historical examples are reports, with no assertion that every example
met the conditions in the preceding discussion.
-/

namespace Talmud.Assembly
open Catalog

/-! ## Seasonal signs and regions

Count the three indications (fresh grain, equinox, fruit) separately
from the three regions (Judea, Transjordan, Galilee). Test a decision
made on at least one ground. Leave zero grounds outside the domain.
-/

inductive Basis where
  | signs | regions
  deriving DecidableEq

def warranted (n : Nat) : Prop := 2 ≤ n
def stands (b : Basis) (n : Nat) : Prop := warranted n ∨ (b = .signs ∧ n = 1)

theorem single_ground (n : Nat) :
    (stands .signs n ∧ ¬ stands .regions n) ↔ n = 1 := by
  simp [stands, warranted]
  omega

theorem advance_vs_effect (b : Basis) (n : Nat) :
    (stands b n ∧ ¬ warranted n) ↔ b = .signs ∧ n = 1 := by
  cases b <;> simp [stands, warranted] <;> omega

/-! ## Intercalation venue, 1:2:32

The rule for Judea and Galilee includes Hanina of Ono's testimony.
The final anonymous qualification supplies the case outside the Land.
Assume that a court outside the Land is available if needed.
-/

inductive Place where
  | judea | galilee | abroad
  deriving DecidableEq
open Place

def proper (j g : Bool) : Place → Prop
  | judea => j = true
  | galilee => j = false ∧ g = true
  | abroad => j = false ∧ g = false

/-- The question after a decision is taken. Actual proceedings at
a venue imply that proceedings there were feasible. -/
def effective (j g : Bool) : Place → Prop
  | judea => j = true
  | galilee => g = true
  | abroad => j = false ∧ g = false

def testimony (witness : Person) (j g : Bool) : Prop :=
  witness = «rabbi-hanina-a-man-of-ono» ∧ j = false ∧ g = true

theorem one_venue (j g : Bool) :
    ∃ p, proper j g p ∧ ∀ q, proper j g q → q = p := by
  refine ⟨if j then judea else if g then galilee else abroad, ?_, ?_⟩
  · cases j <;> cases g <;> simp [proper]
  · intro q
    cases j <;> cases g <;> cases q <;> simp [proper]

theorem venue_gap (j g : Bool) (p : Place) :
    (effective j g p ∧ ¬ proper j g p) ↔
      p = galilee ∧ j = true ∧ g = true := by
  cases p <;> cases j <;> cases g <;> simp [effective, proper]

theorem ono_case (j g : Bool) (h : testimony «rabbi-hanina-a-man-of-ono» j g) :
    proper j g galilee ∧ effective j g galilee ∧ ¬ effective j g abroad := by
  simp [proper, effective, h.2.1, h.2.2]

theorem galilee_available (j : Bool) :
    effective j true galilee ∧
    (proper j true galilee ↔ testimony «rabbi-hanina-a-man-of-ono» j true) := by
  simp [proper, effective, testimony]

/-! ## Four reports and a later dispute about expertise, 1:2:33.
The passage explicitly identifies Hanania as Rabbi Yehoshua's nephew,
distinct from the witness of Ono. -/

def reported (p : Person) : Prop :=
  p = jeremiah ∨ p = ezekiel ∨ p = «barukh-ben-neriah» ∨
    p = «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother»

/-- Test the venue rule hypothetically for a reported assembly.
The text of the list alone supplies no availability flags. -/
def compatible (p : Person) (j g : Bool) : Prop := reported p ∧ effective j g abroad

theorem precedents (p : Person) (hp : p = jeremiah ∨ p = ezekiel ∨ p = «barukh-ben-neriah»)
    (j g : Bool) : compatible p j g ↔ j = false ∧ g = false := by
  have h : reported p := by
    unfold reported
    grind
  simp [compatible, effective, h]

theorem reports_alone (p : Person) (hp : reported p) :
    compatible p false false ∧ ¬ compatible p false true := by
  simp [compatible, effective, hp]

/-- Equal competence in calculation suffices for deference to the
assembly in the Land in this exchange. -/
def deferToHanania (scholar : Person) (localCourtMatches : Bool) : Prop :=
  scholar = «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» ∧ localCourtMatches = false

theorem calculation_matters :
    let p := «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother»
    reported p ∧ deferToHanania p false ∧ ¬ deferToHanania p true := by
  simp [reported, deferToHanania]

theorem distinct_witnesses :
    «rabbi-hanina-a-man-of-ono» ≠ «rabbi-hanina-the-son-of-rabbi-yehoshuas-brother» ∧
    ¬ reported «rabbi-hanina-a-man-of-ono» := by
  unfold reported
  decide

/-! ## A thousand in each group or a thousand together, 1:2:34.
Assume two disjoint groups. The alternative identifications of their
occupations are independent of the numerical readings. -/

def eachGroup (reporter teacher : Person) (n a b : Nat) : Prop :=
  reporter = «rabbi-berekhyah» ∧ teacher = «rabbi-helbo» ∧ a = n ∧ b = n

theorem double_total (n a b : Nat) (h : eachGroup «rabbi-berekhyah» «rabbi-helbo» n a b) :
    a + b = 2*n ∧ (a + b = n ↔ n = 0) := by
  unfold eachGroup at h
  omega

theorem difference_in_count (a b c d : Nat)
    (h : eachGroup «rabbi-berekhyah» «rabbi-helbo» 1000 a b) (sages : c+d = 1000) :
    a + b = 2000 ∧ (a+b) - (c+d) = 1000 ∧ (c < a ∨ d < b) := by
  unfold eachGroup at h
  omega

theorem combined_underdetermined (a b : Nat)
    (h : eachGroup «rabbi-berekhyah» «rabbi-helbo» 1000 a b) :
    a = b ∧ ∃ c d : Nat, 0 < c ∧ c < d ∧ c + d = 1000 := by
  unfold eachGroup at h
  exact ⟨by omega, 400, 600, by decide⟩

end Talmud.Assembly
