import VerifiedTalmud.Catalog
/-! 33b:5–7. The first flag marks one who incited others to idolatry; the second records that the new argument is for acquittal rather than conviction. For the inciter the rule is reversed: he is brought back to be convicted, not to be acquitted. -/
namespace Talmud.RetrialToAcquitAndTheInciter
open Catalog

def paragraph5 : List String := ["דיני", "נפשות", "כו':", "ת\"ר", "מניין", "ליוצא", "מבית", "דין", "חייב", "ואמר", "אחד", "יש", "לי", "ללמד", "עליו", "זכות", "מניין", "שמחזירין", "אותו", "ת\"ל", "(שמות", "כג,", "ז)", "נקי", "אל", "תהרג"]
def paragraph6 : List String := ["ומניין", "ליוצא", "מב\"ד", "זכאי", "ואמר", "אחד", "יש", "לי", "ללמד", "עליו", "חובה", "מניין", "שאין", "מחזירין", "אותו", "ת\"ל", "(שמות", "כג,", "ז)", "צדיק", "אל", "תהרג"]
def paragraph7 : List String := ["א\"ר", "שימי", "בר", "אשי", "וחילופא", "למסית", "דכתיב", "(דברים", "יג,", "ט)", "לא", "תחמול", "ולא", "תכסה", "עליו", "רב", "כהנא", "מתני", "(דברים", "יג,", "י)", "מכי", "הרג", "תהרגנו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev bringsBack (inciter newPleaForAcquittal : Bool) : Bool := if inciter then !newPleaForAcquittal else newPleaForAcquittal

def inPassage (p : Person) : Bool :=
  if p = «rav-shimi-b-ashi» then decide ((words.drop 49).take 1 = ["שימי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 5).take 14 = ["ליוצא", "מבית", "דין", "חייב", "ואמר", "אחד", "יש", "לי", "ללמד", "עליו", "זכות", "מניין", "שמחזירין", "אותו"]) ∧
    (bringsBack false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-shimi-b-ashi» = true ∧
     (words.drop 52).take 2 = ["וחילופא", "למסית"]) ∧
    (bringsBack true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.RetrialToAcquitAndTheInciter
