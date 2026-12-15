import VerifiedTalmud.Catalog
/-! 110a:6–7. Like an old or sick priest, a High Priest in acute mourning may give his offering to any priest he wishes, while the service and hide go to the watch; the flags mark old age or sickness and a mourning High Priest. Rav Ashi; anyone the model marks as teaching this is he. -/
namespace Talmud.RavAshiOnTheMourningHighPriest
open Catalog

def paragraph6 : List String := ["אמר", "רב", "אשי", "אם", "היה", "כהן", "גדול", "אונן", "נותנה", "לכל", "כהן", "שירצה", "ועבודתה", "ועורה", "לאנשי", "משמר", "מאי", "קמ\"ל", "תנינא", "כהן", "גדול", "מקריב", "אונן", "ואינו", "אוכל", "ואינו", "חולק", "לאכול", "לערב"]
def paragraph7 : List String := ["ס\"ד", "אמינא", "כי", "חס", "רחמנא", "עליה", "דכהן", "גדול", "לקרובי", "הוא", "אבל", "לשוויי", "שליח", "לא", "מצי", "משוי", "קמ\"ל:"]

def words : List String := paragraph6 ++ paragraph7
abbrev givesToAny (oldOrSick mourningHighPriest : Bool) : Bool := oldOrSick || mourningHighPriest
abbrev taught (p : Person) : Bool := decide (p = «rav-ashi»)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 3).take 9 = ["אם", "היה", "כהן", "גדול", "אונן", "נותנה", "לכל", "כהן", "שירצה"]) ∧
    (givesToAny false true = true ∧ givesToAny true m = true ∧ givesToAny false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["אמר", "רב", "אשי"]) ∧
    (∀ p : Person, taught p = true → p = «rav-ashi») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.RavAshiOnTheMourningHighPriest
