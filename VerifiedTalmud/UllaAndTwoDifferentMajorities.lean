import VerifiedTalmud.Catalog
/-! 52a:7. Ulla transmits a distinction between dislocated ribs and broken ribs. Rabbi Yoḥanan requires a majority of the combined count for either. With equal numbers on both sides a combined majority always entails a majority on at least one side. If the larger count is on the first side, the two tests for dislocation diverge precisely when that count exceeds half a side but the total does not exceed one full side. -/
namespace Talmud.UllaAndTwoDifferentMajorities
open Catalog

def words : List String := ["אמר", "עולא", "בן", "זכאי", "אמר", "נעקרו", "ברוב", "צד", "אחד", "נשתברו", "ברוב", "שני", "צדדין", "רבי", "יוחנן", "אמר", "בין", "נעקרו", "בין", "נשתברו", "ברוב", "שני", "צדדין"]

def side (a b n : Nat) := n < 2*a ∨ n < 2*b
def combined (a b n : Nat) := n < a+b

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (a b n : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["נעקרו", "ברוב", "צד", "אחד"] ∧
     (words.drop 9).take 4 = ["נשתברו", "ברוב", "שני", "צדדין"] ∧
     (words.drop 16).take 7 = ["בין", "נעקרו", "בין", "נשתברו", "ברוב", "שני", "צדדין"]) ∧
    (combined a b n → side a b n) := by
  refine ⟨by decide, ?_⟩
  unfold combined side
  omega

theorem consequence (a b n : Nat) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 5 = ["אמר", "עולא", "בן", "זכאי", "אמר"] ∧
     (words.drop 13).take 7 = ["רבי", "יוחנן", "אמר", "בין", "נעקרו", "בין", "נשתברו"]) ∧
    (b ≤ a → ((side a b n ∧ ¬ combined a b n) ↔ n < 2*a ∧ a+b ≤ n)) := by
  refine ⟨by decide, ?_⟩
  unfold side combined
  omega

end Talmud.UllaAndTwoDifferentMajorities
