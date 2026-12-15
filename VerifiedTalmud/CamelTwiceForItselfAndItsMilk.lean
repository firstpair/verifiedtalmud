import VerifiedTalmud.Catalog
/-! 6b:3. One mention forbids the camel itself and one forbids its milk: two. The flags mark that we follow Rabbi Shimon and that the verse says “et hagamal”. He derives the milk from the word et, which the Rabbis do not expound. Rabbi Shimon of the baraita is taken to be Rabbi Shimon bar Yoḥai. -/
namespace Talmud.CamelTwiceForItselfAndItsMilk
open Catalog

def words : List String := ["ורבנן", "האי", "גמל", "גמל", "מאי", "עבדי", "ליה", "חד", "לאסור", "עצמו", "וחד", "לאסור", "חלבו", "ור'", "שמעון", "לאסור", "חלבו", "מנא", "ליה", "נפקא", "ליה", "מאת", "הגמל", "ורבנן", "אתים", "לא", "דרשי"]

abbrev camelUses (itself milk : Nat) : Nat := itself + milk
abbrev shimonMilkSource (shimonView etHaGamal : Bool) : Bool := shimonView && etHaGamal

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 1 = ["שמעון"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 6 = ["חד", "לאסור", "עצמו", "וחד", "לאסור", "חלבו"]) ∧
    (a = 1 → b = 1 → camelUses a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold camelUses
  omega

theorem consequence (s e : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 19).take 8 = ["נפקא", "ליה", "מאת", "הגמל", "ורבנן", "אתים", "לא", "דרשי"]) ∧
    (shimonMilkSource s e = true ↔ s = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases e <;> decide

end Talmud.CamelTwiceForItselfAndItsMilk
