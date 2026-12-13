import VerifiedTalmud.Catalog

/-!
# Meilah 18a–19b and Temurah 12a:9–11

MODELING: monetary and volume measures are independent integer scales.
All tests concern the specified comparisons alone.
-/

namespace Talmud.Sanctity
open Catalog
set_option autoImplicit false

/-- SOURCE: Meilah 19b:1. For items requiring impairment consider
a single use of each item, with its own benefit and damage. -/
structure Use where
  benefit : Nat
  damage : Nat

def meets (unit : Nat) (u : Use) : Prop :=
  unit ≤ u.benefit ∧ unit ≤ u.damage

theorem half_plus_half (half : Nat) (h : 0 < half) :
    (half + half = 2 * half) ∧ ¬ meets (2*half) ⟨half,half⟩ := by
  simp [meets]
  omega

theorem totals_insufficient (unit : Nat) (h : 0 < unit) :
    ¬ ∃ test : Nat → Nat → Prop, ∀ x y : Use,
      test (x.benefit + y.benefit) (x.damage + y.damage) ↔
        meets unit x ∨ meets unit y := by
  rintro ⟨test,f⟩
  have same := f ⟨unit,unit⟩ ⟨0,0⟩
  have split := f ⟨unit,0⟩ ⟨0,unit⟩
  simp [meets] at same split
  have := split.mp same
  omega

/-- DISPUTE: Meilah 18a. Rava narrows the contrast to the middle
garment and malmala. 'none' denotes the Rabbis. Hold the ordinary
inner and outer garments together as the undisputed case. -/
inductive Cloth where
  | ordinary | middle | malmala
  deriving DecidableEq

def garment (interpreter : Person) (opinion : Option Person)
    (kind : Cloth) (unit : Nat) (u : Use) : Prop :=
  interpreter = «rava» ∧ unit ≤ u.benefit ∧
    (unit ≤ u.damage ∨ (opinion = some «rabbi-akiva» ∧ kind ≠ .ordinary))

theorem garment_gap (kind : Cloth) (unit : Nat) (u : Use) :
    (garment «rava» (some «rabbi-akiva») kind unit u ∧
      ¬ garment «rava» none kind unit u) ↔
    kind ≠ .ordinary ∧ unit ≤ u.benefit ∧ u.damage < unit := by
  simp [garment]
  grind

theorem ordinary_agreement (unit : Nat) (u : Use) :
    (garment «rava» (some «rabbi-akiva») .ordinary unit u ↔ meets unit u) ∧
    (garment «rava» none .ordinary unit u ↔ meets unit u) := by
  simp [garment,meets]

/-- SOURCE: Meilah 19a:9–10. Rav Zevid distinguishes immediate
damage from eventual wear of gold. MODELING: only the second reply,
with a fixed total loss split into present and later components. -/
def delayed (speaker : Person) (now later total : Nat) : Prop :=
  speaker = «rav-zevid» ∧ now = 0 ∧ now + later = total

theorem later_wear (total : Nat) (pos : 0 < total) :
    (∃ later, delayed «rav-zevid» 0 later total) ∧
      ¬ ∀ now later : Nat, now + later = total → now = 0 := by
  exact ⟨⟨total,rfl,rfl,Nat.zero_add _⟩, fun h => by
    have := h total 0 rfl
    omega⟩

/-- SOURCE: Temurah 12a:9–11. One seah of teruma fell into less than
one hundred seah of ordinary produce. One seah is then transferred.
Under proportional mixing the amount of teruma in the transfer is
'part'. It exceeds one part in 101 but cannot exceed the transfer. -/
structure Transfer where
  seah : Nat
  part : Nat
  prohibited : seah < 101 * part
  fits : part ≤ seah

/-- 'fresh' is the amount of new ordinary produce. The remaining
ordinary portion of the transfer also counts in the denominator. -/
def forbids (opinion : Option Person) (t : Transfer) (fresh : Nat) : Prop :=
  let sacred := if opinion = some «rabbi-eliezer-b-hyrcanus» then t.seah else t.part
  fresh + t.seah < 101 * sacred

theorem proportional_implies_full (t : Transfer) (fresh : Nat)
    (h : forbids none t fresh) : forbids (some «rabbi-eliezer-b-hyrcanus») t fresh := by
  simp [forbids] at *
  have := t.fits
  omega

theorem separating_volumes (t : Transfer) (fresh : Nat) :
    (forbids (some «rabbi-eliezer-b-hyrcanus») t fresh ∧ ¬ forbids none t fresh) ↔
    101 * t.part ≤ fresh + t.seah ∧ fresh < 100 * t.seah := by
  simp [forbids]
  omega

/-- Rabbi Ḥiyya bar Abba reports Rabbi Yoḥanan's exclusion of Rabbi
Eliezer. Model agreement with the Mishnah as agreement at every
fresh volume for a fixed transfer. -/
def matchesRule (via source opinion : Person) (t : Transfer) : Prop :=
  via = «rabbi-chiyya-b-abba» ∧ source = «rabbi-yochanan-b-napacha» ∧
  ∀ fresh, forbids (some opinion) t fresh ↔ forbids none t fresh

theorem indistinguishable_only_if_pure (t : Transfer) :
    matchesRule «rabbi-chiyya-b-abba» «rabbi-yochanan-b-napacha»
      «rabbi-eliezer-b-hyrcanus» t ↔ t.part = t.seah := by
  simp [matchesRule,forbids]
  constructor
  · intro h
    have := h (101*t.part-t.seah)
    have := t.prohibited
    have := t.fits
    omega
  · intro h
    simp [h]

theorem exact_boundary (t : Transfer) (mixed : t.part < t.seah) :
    ∃ fresh, forbids (some «rabbi-eliezer-b-hyrcanus») t fresh ∧
      ¬ forbids none t fresh ∧ ∀ smaller, smaller < fresh → forbids none t smaller := by
  refine ⟨101*t.part-t.seah, ?_⟩
  have := t.prohibited
  simp [forbids]
  grind

end Talmud.Sanctity
