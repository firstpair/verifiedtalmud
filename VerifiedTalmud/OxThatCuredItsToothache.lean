import VerifiedTalmud.Catalog
/-! 35a:5–6. The flags mark a benefit to the ox and its act. Rav Pappa’s ox with a toothache broke the lid of a vessel, drank beer and was cured. The flags mark a human actor and an intent to humiliate. Liability for humiliation needs intent, which an ox lacks, so the Sages before Rav Pappa object that the ox cannot be like its owner. -/
namespace Talmud.OxThatCuredItsToothache
open Catalog

def paragraph5 : List String := ["ומי", "איכא", "כי", "האי", "גוונא", "אין", "דההוא", "תורא", "דהוה", "בי", "רב", "פפא", "דהוה", "כיבין", "ליה", "חינכיה", "עייל", "ופתקיה", "לנזייתא", "ושתי", "שיכרא", "ואיתסי"]
def paragraph6 : List String := ["אמרו", "רבנן", "קמיה", "דרב", "פפא", "מי", "מצית", "אמרת", "שורו", "דומיא", "דידיה", "והא", "קתני", "שורו", "שבייש", "פטור", "והוא", "שבייש", "חייב", "שורו", "דומיא", "דידיה", "נתכוון", "לבייש", "היכי", "משכחת", "לה"]

def words : List String := paragraph5 ++ paragraph6
abbrev oxActsForBenefit (benefit act : Bool) := benefit && act
abbrev liableForShame (human intends : Bool) := human && intends

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 10).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 6 = ["עייל", "ופתקיה", "לנזייתא", "ושתי", "שיכרא", "ואיתסי"]) ∧
    (oxActsForBenefit true true = true ∧ oxActsForBenefit false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 35).take 6 = ["שורו", "שבייש", "פטור", "והוא", "שבייש", "חייב"]) ∧
    (liableForShame false i = false ∧ liableForShame true true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.OxThatCuredItsToothache
