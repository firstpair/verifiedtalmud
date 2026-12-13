import VerifiedTalmud.Catalog

/-!
# Mourning signs and the duration of a greeting

SOURCE: Jerusalem Talmud Yevamot 15:1:1–2,7 (Venice). Assume the
couple and the world at peace. Rabbi Yehuda requires tears and torn
garments. Rabbi Hananiah, colleague of the rabbis, offers the memory
of a son who died abroad as an alternative explanation of the tears.

MODELING: A necessary screen is distinct from a sufficient proof.
Only the cause of tears is at issue. Holding the garment fixed in two
possible accounts is a modeling choice. Neither her husband's fate
nor her honesty follows from the alternative cause.

DISPUTE: Rabbi Abba explains a distinction between husband and levir
by choice. Rabbi Hoshaia tests it with a marriage against her will.
We test a proposed explanation using only that feature. The passage
leaves his question open.

SOURCE: Jerusalem Talmud Moed Katan 3:7:17. In the final case the
mourner tore a garment, the person revived and then died. Follow
Schwab in taking the delay to be until the final death. Compare an
ordinary greeting (Rabbi Simon in the name of Rabbi Yehoshua ben Levi)
and a student's greeting to a teacher (Abba bar bar Hana in the name
of Rabbi Yohanan). The earlier cases of mistaken identity and conflicting
reports are separate.

MODELING: Use an inclusive cutoff and arbitrary integral time units.
No measured lengths or order between greetings are assumed.
-/

namespace Talmud.HouseholdTime
open Catalog

def requiredSigns (teacher : Person) (tears torn : Prop) : Prop :=
  teacher = «rabbi-yehudah-b-ilai» ∧ tears ∧ torn

/-- Two possible sources of tears in this limited comparison. -/
def possibleTears (critic : Person) (husband memory observed : Prop) : Prop :=
  critic = «rebbi-hananiah-the-colleague-of-the-rabbis» ∧
  (observed ↔ husband ∨ memory)

theorem different_outcomes (torn : Prop) :
    (requiredSigns «rabbi-yehudah-b-ilai» True torn ∧
     ¬ requiredSigns «rabbi-yehudah-b-ilai» False torn) ↔ torn := by
  simp [requiredSigns]

theorem alternative_cause (tears torn memory : Prop)
    (h : possibleTears «rebbi-hananiah-the-colleague-of-the-rabbis» False memory tears) :
    requiredSigns «rabbi-yehudah-b-ilai» tears torn ↔ memory ∧ torn := by
  simp [requiredSigns, h.2]

/-- Any proposed classifier sees *only* crying and the garment. -/
theorem cause_unrecoverable :
    ¬ ∃ classify : Prop → Prop → Prop, ∀ h m tears torn : Prop,
      possibleTears «rebbi-hananiah-the-colleague-of-the-rabbis» h m tears →
      requiredSigns «rabbi-yehudah-b-ilai» tears torn →
      (classify tears torn ↔ h) := by
  rintro ⟨f, hf⟩
  have signs : requiredSigns «rabbi-yehudah-b-ilai» True True := by
    simp [requiredSigns]
  have yes := hf True False True True (by simp [possibleTears]) signs
  have no := hf False True True True (by simp [possibleTears]) signs
  exact no.mp (yes.mpr trivial)

theorem when_tears_identify (memory : Prop) :
    (∀ h t : Prop,
      possibleTears «rebbi-hananiah-the-colleague-of-the-rabbis» h memory t →
      (t → h)) ↔ ¬ memory := by
  constructor
  · intro test hm
    exact test False True (by simp [possibleTears, hm]) trivial
  · intro hm h t ht yes
    exact (ht.2.mp yes).resolve_right hm

/-- Fit just the two examples in Rabbi Abba's distinction. -/
def fits (teacher : Person) (byChoice : Bool → Prop) : Prop :=
  teacher = «rabbi-abba» ∧ byChoice true ∧ ¬ byChoice false

def forcedCase (critic : Person) (byChoice : Bool → Prop) : Prop :=
  critic = «rabbi-oshaya» ∧ byChoice false

theorem unique_choice_test (test : Bool → Prop) (h : fits «rabbi-abba» test) (b : Bool) :
    test b ↔ b = true := by
  cases b <;> simp [h.2.1, h.2.2]

theorem forced_objection :
    ¬ ∃ test : Bool → Prop, fits «rabbi-abba» test ∧ forcedCase «rabbi-oshaya» test := by
  rintro ⟨test, h, k⟩
  exact h.2.2 k.2

/-- A second tearing is unnecessary when the final event is immediate. -/
def covered (teacher : Person) (ordinary pupil delay : Nat) : Prop :=
  (teacher = «rabbi-yehoshua-b-levi» ∧ delay ≤ ordinary) ∨
  (teacher = «rabbi-yochanan-b-napacha» ∧ delay ≤ pupil)

theorem both_cover (a b d : Nat) :
    (covered «rabbi-yehoshua-b-levi» a b d ∧
     covered «rabbi-yochanan-b-napacha» a b d) ↔ d ≤ min a b := by
  simp [covered, «rabbi-yehoshua-b-levi», «rabbi-yochanan-b-napacha»]
  omega

theorem only_one_covers (a b d : Nat) :
    (¬ (covered «rabbi-yehoshua-b-levi» a b d ↔
        covered «rabbi-yochanan-b-napacha» a b d)) ↔
    min a b < d ∧ d ≤ max a b := by
  simp [covered, «rabbi-yehoshua-b-levi», «rabbi-yochanan-b-napacha»]
  omega

theorem strict_difference (a b : Nat) :
    (∃ d, covered «rabbi-yochanan-b-napacha» a b d ∧
         ¬ covered «rabbi-yehoshua-b-levi» a b d) ↔ a < b := by
  simp [covered, «rabbi-yehoshua-b-levi», «rabbi-yochanan-b-napacha»]
  constructor
  · rintro ⟨d, h, k⟩
    omega
  · intro h
    exact ⟨a + 1, by omega⟩

/-- The delay is known to lie somewhere in a nonempty closed interval. -/
theorem uncertain_delay (a b low high : Nat) (valid : low ≤ high) :
    (∀ d, low ≤ d → d ≤ high →
      (covered «rabbi-yehoshua-b-levi» a b d ↔
       covered «rabbi-yochanan-b-napacha» a b d)) ↔
    a = b ∨ high ≤ min a b ∨ max a b < low := by
  simp [covered, «rabbi-yehoshua-b-levi», «rabbi-yochanan-b-napacha»]
  constructor
  · intro h
    specialize h (min high (max a b))
    omega
  · intro h d l u
    omega

end Talmud.HouseholdTime
