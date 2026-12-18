import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8a:6–8. The flag marks the stringent analogy, to a wife’s sister, over the lenient one, to a brother’s wife. The numbers count the prohibitions in the source case and in the case derived. -/
namespace Talmud.WhichAnalogyForForbiddenRelations
open Catalog

def paragraph6 : List String := ["ואי", "בעית", "אימא", "אתיא", "בהיקישא", "מדרבי", "יונה", "דאמר", "רבי", "יונה", "ואיתימא", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "קרא", "(ויקרא", "יח,", "כט)", "כי", "כל", "אשר", "יעשה", "מכל", "התועבות", "האלה", "ונכרתו", "הוקשו", "כל", "העריות", "כולן", "לאשת", "אח", "מה", "אשת", "אח", "שריא", "אף", "כל", "עריות", "נמי", "שריין", "כתב", "רחמנא", "עליה"]
def paragraph7 : List String := ["אמר", "ליה", "רב", "אחא", "מדפתי", "לרבינא", "מכדי", "כל", "עריות", "איכא", "לאקושינהו", "לאשת", "אח", "ואיכא", "לאקושינהו", "לאחות", "אשה", "מאי", "חזית", "דאקשת", "לאחות", "אשה", "אקשינהו", "לאשת", "אח"]
def paragraph8 : List String := ["איבעית", "אימא", "לקולא", "וחומרא", "לחומרא", "מקשינן", "איבעית", "אימא", "הכא", "תרי", "איסורי", "והכא", "תרי", "איסורי", "ותרי", "מתרי", "ילפינן", "אבל", "הכא", "חדא", "איסורא", "ותרי", "מחדא", "לא", "ילפינן"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev chosen (stringent : Bool) := stringent
abbrev derivable (sources targets : Nat) : Bool := decide (targets ≤ sources)

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-of-difti» then decide ((words.drop 49).take 3 = ["רב", "אחא", "מדפתי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((paragraph6.drop 8).take 2 = ["רבי", "יונה"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((paragraph6.drop 11).take 5 = ["רב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «ravina-(i)» then decide ((paragraph7.drop 5).take 1 = ["לרבינא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rabbi-yonah» = true ∧
     participant «rav-huna-b-r-yehoshua» = true ∧
     participant «ravina-(i)» = true) ∧
    ((inPassage «rav-aha-of-difti» = true ∧
     (words.drop 64).take 5 = ["מאי", "חזית", "דאקשת", "לאחות", "אשה"]) ∧
    (chosen s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (participant «rabbi-yonah» = true ∧
     participant «rav-huna-b-r-yehoshua» = true ∧
     participant «ravina-(i)» = true) ∧
    ((inPassage «rav-aha-of-difti» = true ∧
     (words.drop 93).take 4 = ["ותרי", "מחדא", "לא", "ילפינן"]) ∧
    (derivable 2 2 = true ∧ derivable 1 2 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhichAnalogyForForbiddenRelations
