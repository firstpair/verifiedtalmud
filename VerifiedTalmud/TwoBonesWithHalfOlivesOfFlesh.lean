import VerifiedTalmud.Catalog
/-! 119b:15–16. The number counts half olive-bulks; two halves make an olive-bulk and the overshadowing house is impure. Yehuda ben Nekosa asks, in the name of Rabbi Ya’akov (left unnamed: which Rabbi Ya’akov is not settled), how they join to an olive-bulk. -/
namespace Talmud.TwoBonesWithHalfOlivesOfFlesh
open Catalog

def paragraph15 : List String := ["גופא", "שני", "עצמות", "ועליהן", "שני", "חצאי", "זיתים", "והכניס", "ראשיהן", "שנים", "לבית", "והבית", "מאהיל", "עליהן", "הבית", "טמא"]
def paragraph16 : List String := ["יהודה", "בן", "נקוסא", "אומר", "משום", "רבי", "יעקב", "היאך", "שני", "עצמות", "מצטרפין", "לכזית"]

def words : List String := paragraph15 ++ paragraph16
abbrev combined (halves : Nat) : Bool := decide (halves ≥ 2)
abbrev asksHow (p : Person) : Bool := p = «rabbi-yehuda-b-nekosa»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-b-nekosa» then decide ((words.drop 16).take 3 = ["יהודה", "בן", "נקוסא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehuda-b-nekosa» = true ∧
     (words.drop 1).take 6 = ["שני", "עצמות", "ועליהן", "שני", "חצאי", "זיתים"]) ∧
    (combined 2 = true ∧ combined 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehuda-b-nekosa» = true ∧
     (words.drop 23).take 4 = ["היאך", "שני", "עצמות", "מצטרפין"]) ∧
    (asksHow «rabbi-yehuda-b-nekosa» = true ∧ combined 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoBonesWithHalfOlivesOfFlesh
