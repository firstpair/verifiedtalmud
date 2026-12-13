import VerifiedTalmud.Catalog

/-!
# Counts, town regulations and two readings of rent

SOURCE: Jerusalem Talmud Makkot 2:6:2,12 (Venice). Moses designated
three, then another three were designated. The projected totals are
nine anonymously, twelve for Abba Shaul and fifteen for Rabbi Nehorai.
Guggenheimer notes parallel traditions with variant attributions.
Only the local readings are modeled.

MODELING: All six original designations are counted once. Additional
groups contain three towns. No historical availability is inferred.

SOURCE: 2:6:6 compares two presses with two crafts. At 2:7:1 the
Mishnah assigns rent to Rabbi Yehuda and no rent to Rabbi Meir.
The closing quotation of 2:7:2 in Venice reverses these names.
Guggenheimer prints a correction restoring the first assignment.
Keep both readings explicit, leaving the identity of the payer open.

SOURCE: 2:7:3. Rabbi Zeira reports Mar Ukva's fifty-cubit rope
requirement and Rav Hisda's exclusion of Levitical towns and the
other named site from strip measurement. Model necessary conditions
only. No positive authorization follows from passing these tests.
-/

namespace Talmud.RefugeTowns
open Catalog

def total (first teacher : Person) (n : Nat) :=
  first = moses ∧ ((teacher = «abba-shaul» ∧ n = 12) ∨
    (teacher = «rabbi-nehorai» ∧ n = 15))

theorem extra_groups (a b : Nat)
    (x : total moses «abba-shaul» (6 + 3*a))
    (y : total moses «rabbi-nehorai» (6 + 3*b)) :
    a = 2 ∧ b = a + 1 := by
  simp [total, «abba-shaul», «rabbi-nehorai»] at x y
  omega

theorem equal_steps (a b : Nat)
    (x : total moses «abba-shaul» a) (y : total moses «rabbi-nehorai» b) :
    2*a = 9 + b ∧ a - 9 = 9 - 6 := by
  simp [total, «abba-shaul», «rabbi-nehorai»] at x y
  omega

theorem threshold_distinguishes (a b k : Nat)
    (x : total moses «abba-shaul» a) (y : total moses «rabbi-nehorai» b) :
    ((a < k ∧ k ≤ b) ∧ k % 3 = 0) ↔ k = 15 := by
  simp [total, «abba-shaul», «rabbi-nehorai»] at x y
  omega

/-- A proposal contains any subset of the four activities mentioned. -/
structure Trades where
  wine : Prop
  oil : Prop
  rope : Prop
  glass : Prop

def common (t : Trades) := ¬ t.rope ∧ ¬ t.glass

def stricter (p : Person) (t : Trades) :=
  p = «rabbi-nehemiyah» ∧ common t ∧ ¬ t.wine ∧ ¬ t.oil

theorem press_dispute (t : Trades) :
    (common t ∧ ¬ stricter «rabbi-nehemiyah» t) ↔
    (t.wine ∨ t.oil) ∧ ¬ t.rope ∧ ¬ t.glass := by
  simp [stricter, common]
  grind

theorem remove_wine_only (t : Trades) :
    (¬ stricter «rabbi-nehemiyah» t ∧
      stricter «rabbi-nehemiyah» { t with wine := False }) ↔
    t.wine ∧ ¬ t.oil ∧ common t := by
  simp [stricter, common]
  grind

inductive Reading where
  | mishnah | quotation
  deriving DecidableEq


def rent (r : Reading) (p : Person) :=
  match r with
  | .mishnah => p = «rabbi-yehudah-b-ilai»
  | .quotation => p = «rabbi-meir»

def resumesOffice (p : Person) := p = «rabbi-meir»

theorem rent_reversal (p : Person)
    (h : p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai») :
    rent .quotation p ↔ ¬ rent .mishnah p := by
  rcases h with rfl | rfl <;> simp [rent,«rabbi-meir»,«rabbi-yehudah-b-ilai»]

theorem rent_and_office (r : Reading) (p : Person)
    (h : p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai») :
    ((rent r p ↔ resumesOffice p) ↔ r = .quotation) := by
  rcases h with rfl | rfl <;> cases r <;>
    simp [rent,resumesOffice,«rabbi-meir»,«rabbi-yehudah-b-ilai»]

theorem unpaid_and_restored (r : Reading) :
    (∃ p, (p = «rabbi-meir» ∨ p = «rabbi-yehudah-b-ilai») ∧
      ¬ rent r p ∧ resumesOffice p) ↔ r = .mishnah := by
  cases r <;> simp [rent,resumesOffice,«rabbi-meir»,«rabbi-yehudah-b-ilai»]

def rope (reporter source : Person) (n : Nat) :=
  reporter = «rav-zera» ∧ source = «mar-ukva» ∧ n = 50

def site (reporter source : Person) (levitical otherExcluded : Prop) :=
  reporter = «rav-zera» ∧ source = «rav-chisda» ∧ ¬ levitical ∧ ¬ otherExcluded

theorem rope_not_sufficient (a b : Prop) :
    (∃ n, rope «rav-zera» «mar-ukva» n ∧ ¬ site «rav-zera» «rav-chisda» a b)
      ↔ a ∨ b := by
  simp [rope,site]
  grind

theorem derivative_objection (n : Nat) (derived mayStrip : Prop)
    (length : rope «rav-zera» «mar-ukva» n)
    (inherits : derived → mayStrip → site «rav-zera» «rav-chisda» True False) :
    n = 50 ∧ (mayStrip → ¬ derived) := by
  exact ⟨length.2.2,fun hs hd => (inherits hd hs).2.2.1 trivial⟩

end Talmud.RefugeTowns
