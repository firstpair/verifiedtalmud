import VerifiedTalmud.Catalog

namespace Talmud.WidowSupport
open Catalog

/- SOURCE: Jerusalem Ketubot 11:2:1–5. Shimon makes an unsupervised
sale depend on maintenance. Compare two reports through Rav Judah,
Yose's qualification to one of them, and the distinct rule for arrears.
MODELING: Start with an existing right and vary only one event. A
requirement to prove payment, a claim for arrears and continuing
eligibility are different questions. The difficult second contractual
case in paragraph 2 is not normalized to its apparent converse. -/

def privateSale (authority : Person) (maintenance : Prop) :=
  authority = «shimon-bar-yochai» ∧ maintenance

inductive Event where | waiver | freeClaim | forcedClaim deriving DecidableEq

-- Keep each report partial. Yose's qualification is an explicit switch.
def rule (via teacher : Person) (qualify : Bool) (e : Event) : Option Bool :=
  if via ≠ «rav-yehudah-b-yechezkel» then none
  else if teacher = «shmuel-(amora)» ∧ e = .waiver then some true
  else if teacher = rav ∧ e ≠ .waiver then some (qualify && e == .forcedClaim)
  else none

theorem domains (e : Event) (b : Bool) :
    (rule «rav-yehudah-b-yechezkel» «shmuel-(amora)» b e = none ↔
      rule «rav-yehudah-b-yechezkel» rav b e ≠ none) ∧
    (rule «rav-yehudah-b-yechezkel» rav b e = none ↔ e = .waiver) := by
  cases e <;> simp [rule, rav, «shmuel-(amora)»]

theorem forceOnly (e : Event) :
    rule «rav-yehudah-b-yechezkel» rav false e ≠
      rule «rav-yehudah-b-yechezkel» rav true e ↔ e = .forcedClaim := by
  cases e <;> simp [rule, rav, «shmuel-(amora)»]

def keeps (e : Event) :=
  rule «rav-yehudah-b-yechezkel» «shmuel-(amora)» true e = some true ∨
    rule «rav-yehudah-b-yechezkel» rav true e = some true

theorem saleConsequence (e : Event) :
    privateSale «shimon-bar-yochai» (keeps e) ↔ e ≠ .freeClaim := by
  cases e <;> simp [privateSale, keeps, rule, rav, «shmuel-(amora)»]

-- The base statement says two or three months and then refers to those
-- three. Use three throughout, not a general statute of limitations.
def arrears (via : Person) (borrowed pledged : Prop) :=
  via = «rabbi-elazar-b-pedat» ∧ (borrowed ∨ pledged)

theorem collateralMatters (borrowed : Prop) :
    (¬ (arrears «rabbi-elazar-b-pedat» borrowed False ↔
      arrears «rabbi-elazar-b-pedat» borrowed True)) ↔ ¬ borrowed := by
  simp [arrears]

theorem oneProtection (a b : Prop) :
    (arrears «rabbi-elazar-b-pedat» a b ∧
      (¬ arrears «rabbi-elazar-b-pedat» False b ∨
       ¬ arrears «rabbi-elazar-b-pedat» a False)) ↔ ¬ (a ↔ b) := by
  unfold arrears
  grind

theorem continuingRightDoesNotSettlePast (past : Prop) :
    ∃ borrowed pledged, privateSale «shimon-bar-yochai» (keeps .waiver) ∧
      (arrears «rabbi-elazar-b-pedat» borrowed pledged ↔ past) := by
  refine ⟨past, False, (saleConsequence _).mpr (by decide), ?_⟩
  simp [arrears]

end Talmud.WidowSupport
