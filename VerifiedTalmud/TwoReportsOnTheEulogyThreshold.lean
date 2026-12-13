import VerifiedTalmud.Catalog
/-! 24b:5. Rabbi Meir’s report separates the two ages by two years. Rabbi Yehuda’s report narrows the difference to one year, with its lower threshold equal to the other report’s upper one. Applying the lower threshold to children of elderly parents, the reports give different answers precisely at ages three and four in completed years. -/
namespace Talmud.TwoReportsOnTheEulogyThreshold
open Catalog

def words : List String := ["ומה", "הן", "בהספד", "רבי", "מאיר", "בשם", "רבי", "ישמעאל", "אומר", "עניים", "בני", "שלש", "עשירים", "בני", "חמש", "רבי", "יהודה", "אומר", "משמו", "עניים", "בני", "חמש", "עשירים", "בני", "שש", "ובני", "זקנים", "כבני", "עניים"]

def thresholds (mPoor mRich yPoor yRich : Nat) := mPoor = 3 ∧ mRich = 5 ∧ yPoor = 5 ∧ yRich = 6

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["רבי", "מאיר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 6 = ["עניים", "בני", "שלש", "עשירים", "בני", "חמש"] ∧
     (words.drop 19).take 6 = ["עניים", "בני", "חמש", "עשירים", "בני", "שש"]) ∧
    (thresholds a b c d → b-a = 2 ∧ d-c = 1 ∧ c = b) := by
  refine ⟨by decide, ?_⟩
  unfold thresholds
  omega

theorem consequence (a b c d n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["רבי", "מאיר", "בשם", "רבי", "ישמעאל"] ∧
     (words.drop 15).take 4 = ["רבי", "יהודה", "אומר", "משמו"] ∧
     (words.drop 25).take 4 = ["ובני", "זקנים", "כבני", "עניים"]) ∧
    (thresholds a b c d → ((a ≤ n ∧ n < c) ↔ n = 3 ∨ n = 4)) := by
  refine ⟨by decide, ?_⟩
  unfold thresholds
  omega

end Talmud.TwoReportsOnTheEulogyThreshold
