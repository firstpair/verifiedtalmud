import VerifiedTalmud.Catalog

/-!
# A second field and the basis of valuation

SOURCE: Jerusalem Talmud Bava Kamma 6:2:1,4–5, Venice. After an
accidental fall distinguish crossing to another field from reaching it
via the public domain. "Exempt" is from full damages, leaving payment
for benefit. Bava Kamma 58a:6–7 instead discusses beds, exit and return.

MODELING: Assume a genuine accident, no independent negligence and only
the stated routes. Each calculation compares two valuations supplied
as inputs. A change of rule need not change the numerical amount.

SOURCE: Bava Kamma 58b:8 and Jerusalem 6:2:5 each give sixtyfold
comparisons with different attributions. Preserve field area and
stalk count as different units. Measure area in half-beit-se'ah units.
The unqualified Bavli Hizkiyah is indexed conventionally as Hizkiyah
son of Hiyya. The Jerusalem school has its own collective catalog entry.

DISPUTE: At Bava Kamma 59a:10–13 the anonymous answer leaves the vine
deduction unattributed. Follow Abaye's identification only conditionally.
Assume the benefit to the vine does not exceed the gross ripe-fruit value.
-/

namespace Talmud.CropValue
open Catalog

def full (p : Person) (other publicRoute : Prop) : Prop :=
  other ∧ (p = «rabbi-yose-b-chanina» ∨
    ((p = «rabbi-yochanan-b-napacha» ∨ p = «rabbi-shimon-b-lakish») ∧ publicRoute))

theorem adjacent_only (other road : Prop) :
    (full «rabbi-yose-b-chanina» other road ∧
      ¬ full «rabbi-yochanan-b-napacha» other road ∧
      ¬ full «rabbi-shimon-b-lakish» other road) ↔ other ∧ ¬ road := by
  simp [full, «rabbi-yose-b-chanina», «rabbi-yochanan-b-napacha», «rabbi-shimon-b-lakish»]
  grind

def charge (p : Person) (other road : Prop) (damage benefit amount : Nat) :=
  (full p other road ∧ amount = damage) ∨ (¬ full p other road ∧ amount = benefit)

theorem amount_gap (other road : Prop) (d b x y : Nat)
    (h : charge «rabbi-yose-b-chanina» other road d b x)
    (k : charge «rabbi-shimon-b-lakish» other road d b y) :
    x ≠ y ↔ other ∧ ¬ road ∧ d ≠ b := by
  simp [charge, full, «rabbi-yose-b-chanina», «rabbi-shimon-b-lakish»] at h k
  grind

def exitTest (reader teacher : Person) (knownExit returned : Prop) :=
  reader = «rav-pappa» ∧ teacher = «rabbi-yochanan-b-napacha» ∧ knownExit ∧ returned

theorem unobserved_return (e r knownReturn : Prop) :
    (exitTest «rav-pappa» «rabbi-yochanan-b-napacha» e r ∧ ¬ (e ∧ r ∧ knownReturn)) ↔
      e ∧ r ∧ ¬ knownReturn := by
  simp [exitTest]
  grind

inductive Basis where
  | area (halves : Nat)
  | stalks (count : Nat)
  deriving DecidableEq

def babylon (p : Person) (unit context : Basis) :=
  (p = «rabbi-yose-b-chanina» ∧ unit = .area 2 ∧ context = .area 120) ∨
  (p = «rabbi-yannai» ∧ unit = .area 1 ∧ context = .area 60) ∨
  (p = «hizkiyah-b-hiyya» ∧ unit = .stalks 1 ∧ context = .stalks 60)

def jerusalem (p : Person) (unit context : Basis) :=
  (p = «the-house-of-rebbi-yanna» ∧ unit = .area 1 ∧ context = .area 60) ∨
  (p = «rabbi-yose-b-chanina» ∧ unit = .stalks 1 ∧ context = .stalks 60)

theorem area_ratio (a b c d : Nat)
    (x : babylon «rabbi-yose-b-chanina» (.area a) (.area b))
    (y : babylon «rabbi-yannai» (.area c) (.area d)) :
    a = 2*c ∧ b = 2*d ∧ b = 60*a ∧ d = 60*c := by
  simp [babylon, «rabbi-yose-b-chanina», «rabbi-yannai»] at x y
  omega

theorem shared_area (u c : Basis) :
    babylon «rabbi-yannai» u c ↔ jerusalem «the-house-of-rebbi-yanna» u c := by
  simp [babylon, jerusalem, «rabbi-yannai», «rabbi-yose-b-chanina»,
    «hizkiyah-b-hiyya», «the-house-of-rebbi-yanna»]

theorem stalk_attribution (u c : Basis) :
    jerusalem «rabbi-yose-b-chanina» u c ↔
      (babylon «hizkiyah-b-hiyya» u c ∧ ¬ babylon «rabbi-yose-b-chanina» u c) := by
  simp [babylon, jerusalem, «rabbi-yannai», «rabbi-yose-b-chanina»,
    «hizkiyah-b-hiyya», «the-house-of-rebbi-yanna»]
  grind

/-- The early grain implication is one-way. Model only its applicability. -/
def early (speaker source : Person) (ripeness total : Nat) :=
  speaker = «rabbi-shimon-b-yehudah» ∧ source = «rabbi-akiva» ∧ 3*ripeness < total

theorem last_early (r total : Nat) (positive : 0 < total) :
    (early «rabbi-shimon-b-yehudah» «rabbi-akiva» r total ∧
      ¬ early «rabbi-shimon-b-yehudah» «rabbi-akiva» (r+1) total) ↔
    r = (total - 1) / 3 := by
  simp [early]
  omega

def vine (reader p : Person) (gross saving amount : Nat) :=
  reader = abaye ∧ ((p = «rabbi-yehoshua-b-hananyah» ∧ amount = gross) ∨
     (p = «rabbi-shimon-b-yehudah» ∧ amount + saving = gross))

theorem vine_difference (g s a b : Nat)
    (x : vine abaye «rabbi-yehoshua-b-hananyah» g s a)
    (y : vine abaye «rabbi-shimon-b-yehudah» g s b) :
    a = b + s ∧ (b < a ↔ 0 < s) := by
  simp [vine, «rabbi-yehoshua-b-hananyah», «rabbi-shimon-b-yehudah»] at x y
  omega

theorem zero_payment (g s : Nat) :
    vine abaye «rabbi-shimon-b-yehudah» g s 0 ↔ g = s := by
  simp [vine, «rabbi-yehoshua-b-hananyah», «rabbi-shimon-b-yehudah», eq_comm]

def ripe (reader teacher : Person) (price qty amount : Nat) :=
  reader = rav ∧ teacher = «shimon-bar-yochai» ∧ amount = qty * price

theorem ripe_additive (p a b x y : Nat)
    (h : ripe rav «shimon-bar-yochai» p a x) (k : ripe rav «shimon-bar-yochai» p b y) :
    ripe rav «shimon-bar-yochai» p (a+b) (x+y) := by
  exact ⟨rfl, rfl, by rw [h.2.2, k.2.2, Nat.add_mul]⟩

end Talmud.CropValue
