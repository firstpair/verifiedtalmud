import VerifiedTalmud.Catalog
/-! 148b:16–18. Model the proposed presumption of prior arrangement in the shepherd case. The later declaration may have a separate rabbinic role. Test the later resolution of Rabbi Yohanan’s statements separately from the earlier presumption. Track only the stated restriction on initiating the act. -/
namespace Talmud.PriorArrangementAndFixedObligations
open Catalog

def paragraph16 : List String := ["והא", "אנן", "תנן", "אין", "נמנין", "על", "הבהמה", "בתחילה", "ביו\"ט", "שאני", "הכא", "כיון", "דרגיל", "אצלו", "כמאן", "דאימני", "ביה", "מעיקרא", "דמי"]
def paragraph17 : List String := ["והא", "תני", "רבי", "הושעיא", "הולך", "אדם", "אצל", "רועה", "הרגיל", "אצלו", "ונותן", "לו", "טלה", "לפסחו", "ומקדישו", "ויוצא", "בו", "התם", "נמי", "כיון", "דרגיל", "אצלו", "אקדושי", "ליה", "מעיקרא", "והא", "מקדיש", "קתני", "הקדש", "עילוי", "מדרבנן"]
def paragraph18 : List String := ["ומי", "אמר", "ר'", "יוחנן", "הכי", "והא", "אמר", "ר'", "יוחנן", "הלכה", "כסתם", "משנה", "ותנן", "לא", "מקדישין", "ולא", "מעריכין", "ולא", "מחרימין", "ולא", "מגביהין", "תרומות", "ומעשרות", "כל", "אלו", "ביו\"ט", "אמרו", "ק\"ו", "בשבת", "לא", "קשיא", "כאן", "בחובות", "שקבוע", "להן", "זמן", "כאן", "בחובות", "שאין", "קבוע", "להן", "זמן:"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev treatedAsPrior (explicit regular : Bool) := explicit || regular
abbrev initialRestriction (fixed prior : Bool) := !fixed && !prior

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 21).take 2 = ["רבי", "הושעיא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 52).take 2 = ["ר'", "יוחנן"]) else
  false

theorem textualCase (e r : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 8 = ["כיון", "דרגיל", "אצלו", "כמאן", "דאימני", "ביה", "מעיקרא", "דמי"] ∧
     (words.drop 19).take 4 = ["והא", "תני", "רבי", "הושעיא"] ∧
     (words.drop 41).take 3 = ["אקדושי", "ליה", "מעיקרא"]) ∧
    (treatedAsPrior e r ≠ e ↔ e = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 55).take 7 = ["והא", "אמר", "ר'", "יוחנן", "הלכה", "כסתם", "משנה"] ∧
     (words.drop 81).take 11 = ["כאן", "בחובות", "שקבוע", "להן", "זמן", "כאן", "בחובות", "שאין", "קבוע", "להן", "זמן:"]) ∧
    (initialRestriction false p ≠ initialRestriction true p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriorArrangementAndFixedObligations
