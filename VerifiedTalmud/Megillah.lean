import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
# Reading the Megillah, Bavli Megillah 2a–5a

SOURCE: The Mishnah's seven cases on 2a:1–4 assume villages eligible
for the assembly-day concession. We take settlement status as given.
MODELING: Dates are days of Adar. All seven weekdays for the fourteenth
are admitted, without applying restrictions of a later fixed calendar.
The calendar, eligibility for the concession and the size of the audience
are separate questions. We give no ruling on contemporary observance.
-/

namespace Talmud.Megillah
open Catalog

inductive Day where
  | sun | mon | tue | wed | thu | fri | sabbath
  deriving DecidableEq
inductive Place where
  | village | town | walled
  deriving DecidableEq
open Day Place

def number : Day → Nat
  | sun => 0 | mon => 1 | tue => 2 | wed => 3
  | thu => 4 | fri => 5 | sabbath => 6

/-- Fourteen is a multiple of seven. -/
def weekday (fourteenth : Day) (date : Nat) : Nat :=
  (number fourteenth + date) % 7

def assembly (d : Day) (date : Nat) : Prop :=
  weekday d date = 1 ∨ weekday d date = 4

def usual : Place → Nat
  | walled => 15
  | _ => 14

/-- The cases given in order of the weekday of the fourteenth. -/
def reading (d : Day) : Place → Nat
  | village => match d with
    | mon | thu => 14
    | tue | fri => 13
    | wed | sabbath => 12
    | sun => 11
  | town => if d = sabbath then 12 else 14
  | walled => if d = fri then 14 else 15

def attribution3 : List String := ["ומי", "אמר", "רב", "הכי", "והאמר", "רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת", "משמיה", "דרב", "פורים", "שחל", "להיות", "בשבת", "ערב", "שבת", "זמנם", "ערב", "שבת", "זמנם", "והא", "שבת", "זמנם", "הוא", "אלא", "לאו", "הכי", "קאמר", "שלא", "בזמנם", "כזמנם", "מה", "זמנם", "אפי'", "ביחיד", "אף", "שלא", "בזמנם", "אפילו", "ביחיד"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-rav-shmuel-b-shilat» then decide ((attribution3.drop 5).take 7 = ["רב", "יהודה", "בריה", "דרב", "שמואל", "בר", "שילת"]) else
  false

theorem calendar_bounds (d : Day) (p : Place) :
    11 ≤ reading d p ∧ reading d p ≤ usual p ∧ usual p ≤ 15 ∧
    weekday d (reading d p) ≠ 6 := by
  cases d <;> cases p <;> decide

theorem exact_range (date : Nat) :
    (∃ d p, reading d p = date) ↔ 11 ≤ date ∧ date ≤ 15 := by
  constructor
  · rintro ⟨d, p, rfl⟩
    have := calendar_bounds d p
    omega
  · intro h
    have : date = 11 ∨ date = 12 ∨ date = 13 ∨ date = 14 ∨ date = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact ⟨sun, village, rfl⟩
    · exact ⟨wed, village, rfl⟩
    · exact ⟨tue, village, rfl⟩
    · exact ⟨mon, town, rfl⟩
    · exact ⟨mon, walled, rfl⟩

theorem latest_assembly (d : Day) (date : Nat) (h : date ≤ 14) :
    assembly d (reading d village) ∧ (assembly d date → date ≤ reading d village) := by
  cases d <;> simp [assembly, weekday, number, reading] <;> omega

theorem previous_assembly :
    assembly mon 10 ∧ 10 < 11 ∧ assembly thu 11 ∧ assembly thu 14 ∧
    reading thu village ≠ 11 := by
  unfold assembly
  decide

theorem town_order (d : Day) :
    reading d town ≤ reading d walled ∧
    (reading d town = reading d walled ↔ d = fri) := by
  cases d <;> decide

/-! ## Who can use the earlier reading?

DISPUTE: In Rav Ashi's preferred attribution (2b:1–5), Rabbi Yose
bar Yehuda gives the restrictive rule for the period there called
"nowadays". Rabbi Yehuda's rule turns on attendance at assemblies.
The former period bundles the calendar and residence conditions on 2a:23.
We test only voluntary advances in villages, assuming all conditions
other than the one under discussion have been met. -/

def advance (speaker : Person) (attends formerPeriod : Bool) (d : Day) : Prop :=
  reading d village < 14 ∧ d ≠ sabbath ∧
    ((speaker = Person.yehuda ∧ attends = true) ∨
     (speaker = «rabbi-yose-b-yehudah» ∧ formerPeriod = true))

theorem local_condition (attends : Bool) (d : Day) :
    advance Person.yehuda attends false d ↔
      attends = true ∧ d ≠ sabbath ∧ ¬ assembly d 14 := by
  cases d <;> cases attends <;> unfold advance assembly <;> decide

theorem disputed_days (attends : Bool) (d : Day) :
    (advance Person.yehuda attends false d ∧ ¬ advance «rabbi-yose-b-yehudah» attends false d) ↔
      attends = true ∧ (d = sun ∨ d = tue ∨ d = wed ∨ d = fri) := by
  cases d <;> cases attends <;> unfold advance <;> decide

/-! ## Friday, 4b:7–17

An anonymous first speaker in each of two baraitot offers a different
alternative. We compare their constraints without identifying the two.
-/

def fridayPrinciple (speaker : Person) (t w : Nat) : Prop :=
  (speaker = rabi ∧ t = 14) ∨
  (speaker = «rabbi-yose-b-chalafta» ∧ t ≤ w)

theorem friday_forced (t w : Nat) (beforeSabbath : w ≤ 14) :
    (fridayPrinciple rabi t w ∧ fridayPrinciple «rabbi-yose-b-chalafta» t w) ↔
    t = reading fri town ∧ w = reading fri walled := by
  have ne : rabi ≠ «rabbi-yose-b-chalafta» := by decide
  simp [fridayPrinciple, reading, ne, Ne.symm ne]
  omega

theorem friday_independent :
    (fridayPrinciple «rabbi-yose-b-chalafta» 13 14 ∧ ¬ fridayPrinciple rabi 13 14) ∧
    (fridayPrinciple rabi 14 13 ∧ ¬ fridayPrinciple «rabbi-yose-b-chalafta» 14 13) := by
  unfold fridayPrinciple
  decide

/-! ## When the fourteenth itself is Shabbat, 4b:18–20 and 5a:3–4 -/

/-- The Gemara narrows the scope of the report transmitted by Rabbi Helbo. -/
def report (transmitter authority : Person) (plan : Place → Nat) : Prop :=
  transmitter = «rabbi-helbo» ∧ authority = «rav-huna» ∧
    ∀ p, plan p < usual p → plan p = reading sabbath village

theorem report_scope :
    report «rabbi-helbo» «rav-huna» (reading sabbath) ∧
      ¬ (∀ p, reading sabbath p = reading sabbath village) := by
  refine ⟨⟨rfl, rfl, ?_⟩, ?_⟩
  · intro p
    cases p <;> decide
  · intro h
    have := h walled
    contradiction

def displacedTown (speaker : Person) (date : Nat) : Prop :=
  (speaker = rabi ∧ date = reading sabbath village) ∨ (speaker = rav ∧ date = 13)

theorem displaced_difference (x y : Nat) (h : displacedTown rabi x)
    (k : displacedTown rav y) :
    (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true) ∧
    (x + 1 = y ∧ weekday sabbath x = 4 ∧ weekday sabbath y = 5) := by
  refine ⟨by decide, ?_⟩
  have ne : rabi ≠ rav := by decide
  simp [displacedTown, ne, Ne.symm ne] at h k
  subst x y
  decide

/-! ## Audience size, 5a:2–4. The rule as reported is distinct from
the care Rav took in a particular incident. -/

def enough (speaker : Person) (onTime : Bool) (people : Nat) : Prop :=
  (speaker = rav ∧ ((onTime = true ∧ 1 ≤ people) ∨ 10 ≤ people)) ∨
  (speaker = «rav-assi» ∧ 10 ≤ people)

theorem quorum_difference (onTime : Bool) (people : Nat) :
    (enough rav onTime people ∧ ¬ enough «rav-assi» onTime people) ↔
      onTime = true ∧ 1 ≤ people ∧ people < 10 := by
  have ne : rav ≠ «rav-assi» := by decide
  cases onTime <;> simp [enough, ne, Ne.symm ne] <;> omega

theorem friday_still_early (date people : Nat) (h : displacedTown rav date) :
    (participant «rav-yehudah-b-rav-shmuel-b-shilat» = true) ∧
    (enough rav (decide (date = usual town)) people ↔ 10 ≤ people) := by
  refine ⟨by decide, ?_⟩
  have ne : rav ≠ rabi := by decide
  simp [displacedTown, ne] at h
  subst date
  simp [enough, usual]

end Talmud.Megillah
