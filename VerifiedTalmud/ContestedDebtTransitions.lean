import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ContestedDebtTransitions
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:19.
MODELING: Compare the two opposite transitions between contested status and recognized loan. Only remission is settled here. Treat Jeremiah's question about civil recovery as distinct. -/

def change (priorLoan : Prop) (nowLoan : Prop) := ¬(priorLoan ↔ nowLoan)

def rule (priorLoan : Prop) (nowLoan : Prop) (remitted : Prop) := (priorLoan ∧ ¬nowLoan → ¬remitted) ∧ (¬priorLoan ∧ nowLoan → remitted)

def attribution19 : List String := ["פְּשִׁיטָא", "דָא", "מִילְתָא", "מִלְוָה", "שֶׁהִיא", "נַעֲשֵׂית", "כַּפְרָנִית", "אֵינָהּ", "מְשַׁמֶּטֶת.", "כַּפְרָנִית", "שֶׁהִיא", "נַעֲשֵׂית", "מִלְוָה", "מְשַׁמֶּטֶת.", "רִבִּי", "יִרְמְיָה", "בָּעֵי", "אַף", "לְמִידַּת", "הַדִּין", "כֵּן", "לֹא", "צוֹרְכָה", "דְלֹא", "מִלְוָה", "שֶׁהִיא", "נַעֲשֵׂית", "כַּפְרָנִית", "גּוֹבֶה.", "[כַּפְרָנִית", "שֶׁהִיא", "נַעֲשֵׂית", "מִלְוָה]", "גּוֹבֶה", "בְּבֵינוֹנִית."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution19.drop 14).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false

theorem currentStatusControls (priorLoan : Prop) (nowLoan : Prop) (remitted : Prop) : (participant «rabbi-yirmeyah» = true) ∧
    (change priorLoan nowLoan → (rule priorLoan nowLoan remitted ↔ (remitted ↔ nowLoan))) := by
  refine ⟨by decide, ?_⟩
  unfold change rule at *
  grind

theorem limitsOnExtrapolation (priorLoan : Prop) (nowLoan : Prop) : (participant «rabbi-yirmeyah» = true) ∧
    (rule priorLoan nowLoan True ∧ rule priorLoan nowLoan False ↔ (priorLoan ↔ nowLoan)) := by
  refine ⟨by decide, ?_⟩
  unfold rule at *
  grind

end Talmud.ContestedDebtTransitions
