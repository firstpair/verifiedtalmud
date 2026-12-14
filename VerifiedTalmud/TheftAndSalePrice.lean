import VerifiedTalmud.Catalog
/-! 18a:11. Measure the theft and the thief’s sale value in the same coin. The first opinion sells him whenever his value does not exceed the theft. Use the figures of the baraita. The repeated sale reflects a theft twice his value. -/
namespace Talmud.TheftAndSalePrice
open Catalog

def words : List String := ["ת\"ר", "גניבו", "אלף", "ושוה", "חמש", "מאות", "נמכר", "וחוזר", "ונמכר", "גניבו", "חמש", "מאות", "ושוה", "אלף", "אינו", "נמכר", "כלל", "ר'", "אליעזר", "אומר", "אם", "היה", "גניבו", "כנגד", "ממכרו", "נמכר", "ואם", "לאו", "אינו", "נמכר"]

def soldFirst (theft worth : Nat) := worth ≤ theft
def soldEliezer (theft worth : Nat) := theft = worth

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 18).take 1 = ["אליעזר"]) else
  false

theorem textualCase (t w : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 10 = ["אם", "היה", "גניבו", "כנגד", "ממכרו", "נמכר", "ואם", "לאו", "אינו", "נמכר"]) ∧
    (soldEliezer t w → soldFirst t w) := by
  refine ⟨by decide, ?_⟩
  unfold soldFirst soldEliezer
  omega

theorem consequence (t w : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 8 = ["גניבו", "אלף", "ושוה", "חמש", "מאות", "נמכר", "וחוזר", "ונמכר"]) ∧
    (t = 1000 → w = 500 → soldFirst t w ∧ ¬ soldEliezer t w ∧ t = 2*w) := by
  refine ⟨by decide, ?_⟩
  unfold soldFirst soldEliezer
  omega

end Talmud.TheftAndSalePrice
