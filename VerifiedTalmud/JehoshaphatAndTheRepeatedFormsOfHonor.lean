import VerifiedTalmud.Catalog
/-! 103b:23. The word offsets of rising, embracing, kissing and speaking are strictly increasing. The two repeated titles occur only after the three gestures in the quoted report. The four words form two adjacent identical pairs. Swapping the middle terms would break that pattern because the two titles differ. -/
namespace Talmud.JehoshaphatAndTheRepeatedFormsOfHonor
open Catalog

def words : List String := ["איני", "והא", "כתיב", "(תהלים", "טו,", "ד)", "ואת", "יראי", "ה'", "יכבד", "ואמר", "מר", "זה", "יהושפט", "מלך", "יהודה", "כשהיה", "רואה", "תלמיד", "חכם", "היה", "עומד", "מכסאו", "ומחבקו", "ומנשקו", "וקורא", "לו", "רבי", "רבי", "מרי", "מרי"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def address := ((words.drop 27).take 4).map letters
def sequence : List Nat := [21, 23, 24, 25]

def inPassage (p : Person) : Bool :=
  if p = «yehoshafat» then decide ((words.drop 13).take 3 = ["יהושפט", "מלך", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «yehoshafat» = true ∧
     (words.drop 17).take 3 = ["רואה", "תלמיד", "חכם"] ∧
     (words.drop 21).take 4 = ["עומד", "מכסאו", "ומחבקו", "ומנשקו"] ∧
     (words.drop 25).take 2 = ["וקורא", "לו"]) ∧
    (sequence.Pairwise (· < ·) ∧ sequence.getLast? = some 25 ∧ 25 < 27) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «yehoshafat» = true ∧
     (words.drop 13).take 3 = ["יהושפט", "מלך", "יהודה"] ∧
     (words.drop 27).take 4 = ["רבי", "רבי", "מרי", "מרי"]) ∧
    (address.length = 4 ∧ address[0]? = address[1]? ∧ address[2]? = address[3]? ∧ address[1]? ≠ address[2]?) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JehoshaphatAndTheRepeatedFormsOfHonor
