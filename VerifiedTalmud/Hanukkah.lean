import VerifiedTalmud.Catalog

/-!
# Two accounts of the changing number of Hanukkah lights, Shabbat 21b

SOURCE: The baraita contrasts the schools of Hillel and Shammai. These
are schools, so neither is identified with a personal name in the catalog.
Ulla reports two explanations without pairing the speakers with them.
Rabbah bar bar Ḥana transmits Rabbi Yoḥanan's story of two elders of Sidon.
The story supplies reasons, but does not identify the elders.

MODELING: a count for one sequence of eight nights at the highest level
of observance. No shamash, household multiplier or ruling on practice.
Index nights from zero. The arithmetic consequences below are deductions.
-/
namespace Talmud.Hanukkah
open Catalog

inductive School | hillel | shammai deriving DecidableEq
inductive Explanation | days | precedent deriving DecidableEq

/-- Counts including the current night on either reading of the calendar. -/
def lights : School → Fin 8 → Nat
  | .hillel, n => n.val + 1
  | .shammai, n => 8 - n.val

def mirror (n : Fin 8) : Fin 8 := ⟨7 - n.val, by omega⟩

theorem reversal (n : Fin 8) :
    lights .hillel (mirror n) = lights .shammai n ∧
    lights .shammai (mirror n) = lights .hillel n := by
  simp only [lights, mirror]; omega

theorem crossing (n : Fin 8) :
    (lights .shammai n > lights .hillel n ↔ n.val < 4) ∧
    (lights .shammai n < lights .hillel n ↔ 4 ≤ n.val) := by
  simp only [lights]; omega

/-- SOURCE: Ulla names the pair, but the passage leaves the assignment open. -/
inductive Assignment | avinDays | zevidaDays

def explains (a : Assignment) (p : Person) : Option Explanation :=
  if p = «rebbi-yose-b-rebbu-abun» then
    some (match a with | .avinDays => .days | .zevidaDays => .precedent)
  else if p = «rabbi-yose-b-zevida» then
    some (match a with | .avinDays => .precedent | .zevidaDays => .days)
  else none

def reports (p : Person) (a : Assignment) (first second : Person) : Prop :=
  p = ulla ∧ explains a first = some .days ∧ explains a second = some .precedent

theorem ulla_both_assignments :
    reports ulla .avinDays «rebbi-yose-b-rebbu-abun» «rabbi-yose-b-zevida» ∧
    reports ulla .zevidaDays «rabbi-yose-b-zevida» «rebbi-yose-b-rebbu-abun» := by
  simp [reports, explains, «rebbi-yose-b-rebbu-abun», «rabbi-yose-b-zevida»]

theorem ulla_pair (a : Assignment) (first second : Person)
    (h : reports ulla a first second) :
    (first = «rebbi-yose-b-rebbu-abun» ∧ second = «rabbi-yose-b-zevida») ∨
    (first = «rabbi-yose-b-zevida» ∧ second = «rebbi-yose-b-rebbu-abun») := by
  cases a <;> simp [reports, explains] at h <;> split at h <;> simp_all <;>
    split at h <;> simp_all

/-- MODELING: the Sidon narrative leaves the ordering of the elders open.
The named people are transmitters. An elder's practice does not follow
from the transmitter's identity. -/
structure Sidon where
  transmitter : Person
  source : Person
  left : School
  right : School
  different : left ≠ right

def fromYohanan (s : Sidon) : Prop :=
  s.transmitter = «rabbah-bar-bar-chanah» ∧ s.source = «rabbi-yochanan-b-napacha»

def witnessed (first second : School) (h : first ≠ second) : Sidon :=
  ⟨«rabbah-bar-bar-chanah», «rabbi-yochanan-b-napacha», first, second, h⟩

theorem report_leaves_order_open :
    ∀ school, ∃ s, fromYohanan s ∧ s.left = school := by
  intro school
  cases school
  · exact ⟨witnessed .hillel .shammai (by decide), ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨witnessed .shammai .hillel (by decide), ⟨rfl, rfl⟩, rfl⟩

theorem sidon_pair_total (s : Sidon) (n : Fin 8) :
    lights s.left n + lights s.right n = 9 := by
  obtain ⟨_, _, a, b, h⟩ := s
  cases a <;> cases b <;> first | contradiction | (simp only [lights]; omega)

/-- Each elder counts the same total over eight nights, despite differing every night. -/
def festival (school : School) : Nat :=
  ((List.finRange 8).map (lights school)).sum

theorem equal_totals (school : School) : festival school = 36 := by
  cases school <;> decide

end Talmud.Hanukkah
