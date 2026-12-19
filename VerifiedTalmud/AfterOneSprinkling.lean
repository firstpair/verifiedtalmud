import VerifiedTalmud.Catalog
/-! 7b:16–17. Ravin bar Rav Adda puts Rav Amram’s baraita to Rava. On the proposed reading residue after one sprinkling still requires laundering before completion of the series. On the reply the departure of the individual dose is decisive. The two readings disagree exactly when their relevant completion flags differ. -/
namespace Talmud.AfterOneSprinkling
open Catalog

def paragraph16 : List String := ["מאי", "לאו", "עד", "שלא", "גמר", "הזאתו", "ומשגמר", "הזאתו", "ש\"מ", "דשירים", "שבאצבע", "כשרים"]
def paragraph17 : List String := ["לא", "עד", "שלא", "יצתה", "מידו", "הזאה", "טעון", "כיבוס", "ומשיצאה", "הזאה", "מידו", "ונתזה", "ממה", "שנשאר", "אין", "טעון", "כיבוס"]

def words : List String := paragraph16 ++ paragraph17
def context7bp15 : List String := ["א\"ל", "רבין", "בר", "רב", "אדא", "לרבא", "אמרי", "תלמידך", "אמר", "רב", "עמרם", "תניא", "היה", "מזה", "ונתזה", "הזאה", "מידו", "אם", "עד", "שלא", "הזה", "טעון", "כיבוס", "משהזה", "אין", "טעון", "כיבוס"]
def wash (wholeSeries doseLeft seriesFinished : Bool) :=
  if wholeSeries then !seriesFinished else !doseLeft
def inPassage (p : Person) : Bool :=
  if p = «ravin-b-rav-adda» then decide ((context7bp15.drop 1).take 4 = ["רבין", "בר", "רב", "אדא"]) else
  if p = «rava» then decide ((context7bp15.drop 5).take 1 = ["לרבא"]) else
  if p = «rav-amram» then decide ((context7bp15.drop 8).take 3 = ["אמר", "רב", "עמרם"]) else
  false

theorem textualCase  :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 2).take 6 = ["עד", "שלא", "גמר", "הזאתו", "ומשגמר", "הזאתו"] ∧
     (words.drop 9).take 3 = ["דשירים", "שבאצבע", "כשרים"]) ∧
    (wash true true false = true ∧ wash false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (leftDose finished : Bool) :
    (inPassage «ravin-b-rav-adda» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-amram» = true ∧
     (words.drop 13).take 7 = ["עד", "שלא", "יצתה", "מידו", "הזאה", "טעון", "כיבוס"] ∧
     (words.drop 23).take 6 = ["ונתזה", "ממה", "שנשאר", "אין", "טעון", "כיבוס"]) ∧
    ((wash false leftDose finished = true ↔ leftDose = false) ∧ (wash false leftDose finished ≠ wash true leftDose finished ↔ leftDose ≠ finished)) := by
  refine ⟨by decide, ?_⟩
  cases leftDose <;> cases finished <;> decide

end Talmud.AfterOneSprinkling
