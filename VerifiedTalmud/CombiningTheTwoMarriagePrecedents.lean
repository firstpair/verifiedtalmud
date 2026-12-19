import VerifiedTalmud.Catalog
/-! 77b:5–7. In the discussion of Rabbi Yoḥanan’s answer to Rabbi Zakkai, compare a second-generation Egyptian man and woman to the proposed mixed marriage. The Egyptian precedent lacks the female exemption but also lacks a transgression. The Ammonite man and Israelite woman supply the case of a prohibited marriage. For each proposed distinguishing feature exactly one of the two precedents avoids it. -/
namespace Talmud.CombiningTheTwoMarriagePrecedents
open Catalog

def paragraph5 : List String := ["מצרי", "שני", "שנשא", "מצרית", "שניה", "יוכיח"]
def paragraph6 : List String := ["מה", "למצרי", "שני", "שנשא", "מצרית", "שניה", "שכן", "אין", "ביאתו", "בעבירה"]
def paragraph7 : List String := ["עמוני", "שנשא", "בת", "ישראל", "יוכיח", "וחזר", "הדין", "וכו'"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
def context77bp1 : List String := ["דתני", "רבי", "זכאי", "קמיה", "דר'", "יוחנן", "(ויקרא", "כא,", "יד)", "כי", "אם", "בתולה", "מעמיו", "יקח", "אשה", "להביא", "גיורת", "מכנה", "שהיא", "כשרה", "לכהונה", "ואמר", "ליה", "אני", "שונה", "עמיו", "מעמיו", "להביא", "בתולה", "הבאה", "מב'", "עממין", "ואת", "אמרת", "גיורת", "מכנה", "ותו", "לא"]
def context77bp4 : List String := ["ולהך", "לישנא", "בת", "מצרי", "שני", "דכשרה", "לכהונה", "מנא", "ליה", "וכי", "תימא", "דיליף", "מעמוני", "שנשא", "בת", "ישראל", "מה", "לעמוני", "שנשא", "בת", "ישראל", "שכן", "נקבות", "מותרות"]
inductive Distinction where
  | womenExempt | marriageLawful
  deriving DecidableEq
def differs (ammonite : Bool) (d : Distinction) := match d with
  | .womenExempt => ammonite
  | .marriageLawful => !ammonite
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context77bp1.drop 4).take 2 = ["דר'", "יוחנן"]) else
  if p = «rabbi-zakkai» then decide ((context77bp1.drop 1).take 2 = ["רבי", "זכאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-zakkai» = true ∧
     (words.drop 0).take 6 = ["מצרי", "שני", "שנשא", "מצרית", "שניה", "יוכיח"] ∧
     (words.drop 12).take 4 = ["שכן", "אין", "ביאתו", "בעבירה"]) ∧
    (((context77bp4.drop 2).take 7 = ["בת", "מצרי", "שני", "דכשרה", "לכהונה", "מנא", "ליה"] ∧ (context77bp4.drop 16).take 8 = ["מה", "לעמוני", "שנשא", "בת", "ישראל", "שכן", "נקבות", "מותרות"]) ∧ (differs false .womenExempt = false ∧ differs false .marriageLawful = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Distinction) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-zakkai» = true ∧
     (words.drop 16).take 8 = ["עמוני", "שנשא", "בת", "ישראל", "יוכיח", "וחזר", "הדין", "וכו'"]) ∧
    (((context77bp4.drop 2).take 7 = ["בת", "מצרי", "שני", "דכשרה", "לכהונה", "מנא", "ליה"] ∧ (context77bp4.drop 16).take 8 = ["מה", "לעמוני", "שנשא", "בת", "ישראל", "שכן", "נקבות", "מותרות"]) ∧ (differs true d ≠ differs false d)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.CombiningTheTwoMarriagePrecedents
