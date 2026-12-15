import VerifiedTalmud.Catalog
/-! 10b:7. Rabbi Shimon (bar Yoḥai, the Tanna) says a sinner’s offering should not be adorned. The flags mark a sinner and oil. One might think that, since it is not adorned, a handful taken with the left hand is valid; the analogy teaches that it needs the right hand. The flags mark the right hand and the analogy. -/
namespace Talmud.SinnersOfferingAndTheLeftHand
open Catalog

def words : List String := ["לא", "נצרכא", "אלא", "לקומץ", "דמנחת", "חוטא", "סלקא", "דעתך", "אמינא", "הואיל", "ואמר", "רבי", "שמעון", "שלא", "יהא", "קרבנו", "מהודר", "כי", "קמיץ", "לה", "נמי", "בשמאל", "תתכשר", "קמשמע", "לן:"]

abbrev adorned (sinner oil : Bool) : Bool := oil && !sinner
abbrev validHandful (rightHand analogy : Bool) : Bool := rightHand || !analogy

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 11).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 13).take 4 = ["שלא", "יהא", "קרבנו", "מהודר"]) ∧
    (adorned true true = false ∧ adorned false true = true ∧ adorned s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 6 = ["כי", "קמיץ", "לה", "נמי", "בשמאל", "תתכשר"]) ∧
    (validHandful false true = false ∧ validHandful true true = true ∧ validHandful h false = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SinnersOfferingAndTheLeftHand
