import VerifiedTalmud.Catalog
/-! 11a:14–15. The flags mark consecrated property and that it was given for atonement. Blood, given for atonement, is not subject to misuse. The school of Rabbi Yishmael is named after the Tanna Rabbi Yishmael ben Elisha. The flags mark that after atonement there is no misuse and that before atonement is like after. “It is the blood that atones” makes the two alike, so no misuse applies before either. -/
namespace Talmud.BloodGivenForAtonementNotMisuse
open Catalog

def paragraph14 : List String := ["מ\"ט", "דמ\"ד", "אין", "מועלין", "אמר", "עולא", "אמר", "קרא", "(ויקרא", "יז,", "יא)", "ואני", "נתתיו", "לכם", "שלכם", "הוא", "דבי", "ר'", "ישמעאל", "תנא", "לכפר", "לכפרה", "נתתיו", "ולא", "למעילה"]
def paragraph15 : List String := ["רבי", "יוחנן", "אמר", "אמר", "קרא", "(ויקרא", "יז,", "יא)", "כי", "הדם", "הוא", "בנפש", "יכפר", "לפני", "כפרה", "כלאחר", "כפרה", "הוא", "מה", "לאחר", "כפרה", "אין", "בו", "מעילה", "אף", "לפני", "כפרה", "אין", "בו", "מעילה"]

def words : List String := paragraph14 ++ paragraph15
abbrev misuseApplies (consecrated givenForAtonement : Bool) : Bool := consecrated && !givenForAtonement
abbrev noMisuseBefore (noneAfter sameAsAfter : Bool) : Bool := noneAfter && sameAsAfter

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 5).take 1 = ["עולא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 18).take 1 = ["ישמעאל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 26).take 1 = ["יוחנן"]) else
  false

theorem textualCase (c g : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 21).take 4 = ["לכפרה", "נתתיו", "ולא", "למעילה"]) ∧
    (misuseApplies c g = true ↔ c = true ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases g <;> decide

theorem consequence (a s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 38).take 5 = ["לפני", "כפרה", "כלאחר", "כפרה", "הוא"]) ∧
    (noMisuseBefore a s = true ↔ a = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases s <;> decide

end Talmud.BloodGivenForAtonementNotMisuse
