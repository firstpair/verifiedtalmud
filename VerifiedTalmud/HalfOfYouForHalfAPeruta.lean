import VerifiedTalmud.Catalog
/-! 7b:3–4. Values are counted in half-perutot. Each half alone is less than a peruta, though together the two reach one; hence the dilemma whether he concluded after the first half or is still counting. Each half is now betrothed with a full peruta; the question is only whether a woman can be betrothed in halves. -/
namespace Talmud.HalfOfYouForHalfAPeruta
open Catalog

def paragraph3 : List String := ["בעי", "רבא", "חצייך", "בחצי", "פרוטה", "וחצייך", "בחצי", "פרוטה", "מהו", "כיון", "דאמר", "לה", "חצי", "פרוטה", "פסקה", "או", "דילמא", "מונה", "והולך", "הוא"]
def paragraph4 : List String := ["אם", "תימצי", "לומר", "מונה", "והולך", "הוא", "חצייך", "בפרוטה", "וחצייך", "בפרוטה", "מהו", "כיון", "דאמר", "לה", "בפרוטה", "ופרוטה", "פסקה", "למילתיה", "או", "דילמא", "כל", "ביומיה", "מונה", "והולך", "הוא"]

def words : List String := paragraph3 ++ paragraph4
abbrev meetsPeruta (halfPerutot : Nat) : Bool := 2 ≤ halfPerutot

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["בעי", "רבא", "חצייך"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 2).take 7 = ["חצייך", "בחצי", "פרוטה", "וחצייך", "בחצי", "פרוטה", "מהו"]) ∧
    (meetsPeruta 1 = false ∧ meetsPeruta (1 + 1) = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 26).take 5 = ["חצייך", "בפרוטה", "וחצייך", "בפרוטה", "מהו"]) ∧
    (meetsPeruta 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfOfYouForHalfAPeruta
