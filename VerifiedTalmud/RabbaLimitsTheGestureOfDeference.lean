import VerifiedTalmud.Catalog
/-! 59b:13. The aligned edition identifies Abaye’s master as Rabba. Assume an eligible recipient of honor under the preceding baraita. Compare only a meal and synagogue reading. The stated concern is a quarrel over precedence. Hold the ordinary reading order fixed. -/
namespace Talmud.RabbaLimitsTheGestureOfDeference
open Catalog

def words : List String := ["ואמר", "מר", "עלה", "לא", "שנו", "אלא", "בסעודה", "אבל", "בבהכ\"נ", "לא", "דאתו", "לאינצויי"]

abbrev defer1573 (meal wishes : Bool) := meal && wishes

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["מר"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 0).take 7 = ["ואמר", "מר", "עלה", "לא", "שנו", "אלא", "בסעודה"]) ∧
    (defer1573 m w = true ↔ m = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 7).take 5 = ["אבל", "בבהכ\"נ", "לא", "דאתו", "לאינצויי"]) ∧
    (defer1573 false w = defer1573 false false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RabbaLimitsTheGestureOfDeference
