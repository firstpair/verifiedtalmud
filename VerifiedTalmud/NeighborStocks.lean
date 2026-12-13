import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Eruvin 6:5:1–2.
MODEL: Compare the three tests in the shared vessel case. 'mixed'
means the wine and oil partnerships rather than two wine partnerships.
Only count cases that need a separate eruv, not quantities of food.
-/

namespace Talmud.NeighborStocks
open Catalog

abbrev needed (speaker : Person) (mixed : Bool) : Prop :=
  speaker = «rebbi-eleazar-b-thaddeus» ∨ (speaker ≠ «shimon-bar-yochai» ∧ mixed = true)

theorem strictSeparation (m : Bool) :
    (needed «rebbi-eleazar-b-thaddeus» m ∧ ¬ needed «shimon-bar-yochai» m) ∧
    ((needed «rebbi-eleazar-b-thaddeus» m ↔ m = true) ↔ m = true) := by
  cases m <;> decide

def casesRequiring (teacher : Person) (wine mixed : Nat) :=
  (if needed teacher false then wine else 0) + (if needed teacher true then mixed else 0)

theorem firstGap (w m : Nat) :
    casesRequiring «rebbi-eleazar-b-thaddeus» w m - m = w ∧
    m - casesRequiring «shimon-bar-yochai» w m = m := by
  simp [casesRequiring,needed,«rebbi-eleazar-b-thaddeus»,«shimon-bar-yochai»]

theorem threeTotals (w m : Nat) :
    (casesRequiring «shimon-bar-yochai» w m < m ∧
      m < casesRequiring «rebbi-eleazar-b-thaddeus» w m) ↔ 0 < w ∧ 0 < m := by
  simp [casesRequiring,needed,«rebbi-eleazar-b-thaddeus»,«shimon-bar-yochai»]
  omega

def consentGround (reader teacher : Person) (informed : Bool) :=
  reader = «rebbi-yose-b-rebbu-abun» ∧ teacher = «rabbi-meir» ∧ informed = false

theorem limitedExplanation (k : Bool) :
    (∀ m, needed «rebbi-eleazar-b-thaddeus» m ↔
      consentGround «rebbi-yose-b-rebbu-abun» «rabbi-meir» k) ↔ k = false := by
  simp [needed,consentGround]

theorem twoGrounds (m k : Bool) :
    (m = true ↔ consentGround «rebbi-yose-b-rebbu-abun» «rabbi-meir» k) ↔ m ≠ k := by
  cases m <;> cases k <;> simp [consentGround]

end Talmud.NeighborStocks
