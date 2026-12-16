import VerifiedTalmud.Catalog
/-! 40a:1. Rav’s answer begins on 39b. A positive admission below the value claimed leaves a positive balance smaller than the original claim. Assume the other requirements for the oath. The proposed proof contrasts value with a specified metal. Rabbi Elazar then offers a third reading, a claim for coins as a class. With metals different, the latter also supplies a match. -/
namespace Talmud.TheGoldDinarAndTheSmallerCoin
open Catalog

def words : List String := ["תדע", "דקא", "תני", "סיפא", "דינר", "זהב", "לי", "בידך", "אין", "לך", "בידי", "אלא", "דינר", "כסף", "וטריסית", "ופונדיון", "ופרוטה", "חייב", "שהכל", "מין", "מטבע", "[אחת]", "הן", "א\"א", "בשלמא", "שוה", "משום", "הכי", "חייב", "אלא", "אי", "אמרת", "דוקא", "אמאי", "חייב"]

abbrev partial895 (claim admitted : Nat) := 0 < admitted ∧ admitted < claim
abbrev match895 (value coins sameMetal : Bool) := value || coins || sameMetal

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 4 = ["תדע", "דקא", "תני", "סיפא"]) else
  false

theorem textualCase (claim paid : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 4).take 10 = ["דינר", "זהב", "לי", "בידך", "אין", "לך", "בידי", "אלא", "דינר", "כסף"]) ∧
    (partial895 claim paid → partial895 claim (claim-paid)) := by
  refine ⟨by decide, ?_⟩
  unfold partial895
  omega

theorem consequence (coins : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 18).take 5 = ["שהכל", "מין", "מטבע", "[אחת]", "הן"] ∧
     (words.drop 29).take 6 = ["אלא", "אי", "אמרת", "דוקא", "אמאי", "חייב"]) ∧
    (match895 false coins false = true ↔ coins = true) := by
  refine ⟨by decide, ?_⟩
  cases coins <;> decide

end Talmud.TheGoldDinarAndTheSmallerCoin
