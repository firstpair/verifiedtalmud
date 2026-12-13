import VerifiedTalmud.Catalog
/-! 68a:8. Rabbi Yehuda uses the earlier payment. The Sages refer to the current estate. Illustrate reassessment by a tenth rounded down, without attributing this formula to the passage. The same payment can persist through ten consecutive asset values. In the same illustrative model identical awards put a sharp upper bound of nine units on the difference between the two valuations, and the endpoints attain it. -/
namespace Talmud.YehudaAndTheTwoDaughtersShares
open Catalog

def words : List String := ["רבי", "יהודה", "אומר", "אם", "השיא", "את", "הבת", "הראשונה", "ינתן", "לשניה", "כדרך", "שנתן", "לראשונה", "וחכ\"א", "פעמים", "שאדם", "עני", "והעשיר", "או", "עשיר", "והעני", "אלא", "שמין", "את", "הנכסים", "ונותנין", "לה:"]

def fromAssessment (assets scale : Nat) := assets / scale

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a p : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 5 = ["ינתן", "לשניה", "כדרך", "שנתן", "לראשונה"] ∧
     (words.drop 21).take 6 = ["אלא", "שמין", "את", "הנכסים", "ונותנין", "לה:"]) ∧
    (fromAssessment a 10 = p ↔ 10*p ≤ a ∧ a < 10*p+10) := by
  refine ⟨by decide, ?_⟩
  unfold fromAssessment; omega

theorem consequence (a b : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 7 = ["פעמים", "שאדם", "עני", "והעשיר", "או", "עשיר", "והעני"] ∧
     (words.drop 22).take 3 = ["שמין", "את", "הנכסים"]) ∧
    (fromAssessment a 10 = fromAssessment b 10 → a ≤ b+9 ∧ b ≤ a+9 ∧ fromAssessment (10*a) 10 = fromAssessment (10*a+9) 10) := by
  refine ⟨by decide, ?_⟩
  unfold fromAssessment; omega

end Talmud.YehudaAndTheTwoDaughtersShares
