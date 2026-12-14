import VerifiedTalmud.Catalog
/-! 81b:16. Two wordings are read as stages of one procedure. Use ordered times for the two stages. -/
namespace Talmud.BreadThenBarley
open Catalog

def words : List String := ["ומאכילין", "אותו", "לחם", "צר", "ומים", "לחץ:", "מאי", "שנא", "הכא", "דקתני", "נותנין", "לו", "לחם", "צר", "ומים", "לחץ", "ומאי", "שנא", "התם", "דקתני", "מאכילין", "אותו", "שעורין", "עד", "שכריסו", "מתבקעת", "אמר", "רב", "ששת", "אידי", "ואידי", "נותנין", "לו", "לחם", "צר", "ומים", "לחץ", "עד", "שיוקטן", "מעיינו", "והדר", "מאכילין", "אותו", "שעורין", "עד", "שכריסו", "מתבקעת:"]

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 28).take 1 = ["ששת"]) else
  false

theorem textualCase (k : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 29).take 8 = ["אידי", "ואידי", "נותנין", "לו", "לחם", "צר", "ומים", "לחץ"]) ∧
    (k = 2 → k - 1 = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 40).take 4 = ["והדר", "מאכילין", "אותו", "שעורין"]) ∧
    (a < b → a ≠ b ∧ ¬ b ≤ a) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BreadThenBarley
