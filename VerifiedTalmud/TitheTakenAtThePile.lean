import VerifiedTalmud.Catalog
/-! 47b:9–10. The second flag records that the grain was already piled when the Levite took his tithe. The passage follows Abaye’s answer to Rav Pappa. The verse requires money that bears a form. -/
namespace Talmud.TitheTakenAtThePile
open Catalog

def paragraph9 : List String := ["מעשר", "ראשון", "כו':", "פשיטא", "לא", "צריכא", "כגון", "שהקדימו", "בכרי", "מהו", "דתימא", "כדאמר", "ליה", "רב", "פפא", "לאביי", "קמ\"ל", "כדשני", "ליה:"]
def paragraph10 : List String := ["מעשר", "שני", "וכו':", "פשיטא", "לא", "צריכא", "שנפדו", "ולא", "נפדו", "כהלכתן", "מעשר", "שני", "כגון", "שפדאו", "על", "גבי", "אסימון", "ורחמנא", "אמר", "(דברים", "יד,", "כה)", "וצרת", "הכסף", "בידך", "כסף", "שיש", "(לו)", "עליו", "צורה", "הקדש", "שחללו", "על", "גבי", "קרקע", "ולא", "פדאו", "בכסף", "ורחמנא", "אמר", "(ויקרא", "כז,", "יט)", "ונתן", "הכסף", "וקם", "לו:"]

def words : List String := paragraph9 ++ paragraph10
abbrev owesTeruma (titheTakenFirst afterPiling : Bool) := titheTakenFirst && afterPiling
abbrev redeemed (onMetal stamped : Bool) := onMetal && stamped

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 13).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 15).take 1 = ["לאביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["כגון", "שהקדימו", "בכרי"]) ∧
    (owesTeruma true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 5 = ["כגון", "שפדאו", "על", "גבי", "אסימון"]) ∧
    (redeemed true s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TitheTakenAtThePile
