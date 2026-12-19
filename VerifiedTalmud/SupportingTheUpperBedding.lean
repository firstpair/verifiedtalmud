import VerifiedTalmud.Catalog
/-! 10a:11–12. Rav Dimi’s report concerns the bedding of the upper sukka. At the extremes of capacity both readings agree about the lower one. When the roof can bear the load only with difficulty, the first tanna counts the upper sukka. Rabbi Yehuda leaves the lower one fit in that case. -/
namespace Talmud.SupportingTheUpperBedding
open Catalog

def paragraph11 : List String := ["מכלל", "דתנא", "קמא", "סבר", "אע\"פ", "שאינה", "ראויה", "לקבל", "פסולה"]
def paragraph12 : List String := ["איכא", "בינייהו", "דיכולה", "לקבל", "על", "ידי", "הדחק:"]

def words : List String := paragraph11 ++ paragraph12
def context10ap8 : List String := ["תנן", "רבי", "יהודה", "אומר", "אם", "אין", "דיורין", "בעליונה", "התחתונה", "כשרה"]
def context10ap10 : List String := ["כי", "אתא", "רב", "דימי", "אמר", "אמרי", "במערבא", "אם", "אין", "התחתונה", "יכולה", "לקבל", "כרים", "וכסתות", "של", "עליונה", "התחתונה", "כשרה"]
inductive Strength where
  | none | strained | easy
  deriving DecidableEq
def lowerFit (yehuda : Bool) : Strength → Bool
  | .none => true
  | .strained => yehuda
  | .easy => false
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((context10ap8.drop 1).take 2 = ["רבי", "יהודה"]) else
  if p = «rav-dimi» then decide ((context10ap10.drop 2).take 2 = ["רב", "דימי"]) else
  false

theorem textualCase (view : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 0).take 9 = ["מכלל", "דתנא", "קמא", "סבר", "אע\"פ", "שאינה", "ראויה", "לקבל", "פסולה"]) ∧
    (((context10ap10.drop 7).take 11 = ["אם", "אין", "התחתונה", "יכולה", "לקבל", "כרים", "וכסתות", "של", "עליונה", "התחתונה", "כשרה"]) ∧ (lowerFit view .none = true ∧ lowerFit view .easy = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases view <;> decide

theorem consequence (s : Strength) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 9).take 7 = ["איכא", "בינייהו", "דיכולה", "לקבל", "על", "ידי", "הדחק:"]) ∧
    (((context10ap10.drop 7).take 11 = ["אם", "אין", "התחתונה", "יכולה", "לקבל", "כרים", "וכסתות", "של", "עליונה", "התחתונה", "כשרה"]) ∧ (lowerFit true s ≠ lowerFit false s ↔ s = .strained)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SupportingTheUpperBedding
