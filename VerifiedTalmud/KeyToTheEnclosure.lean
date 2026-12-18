import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 31a:6–7. On that reading only the key matters, whatever the distance. Near the city it qualifies without a key, and with a key it qualifies anywhere inside the Shabbat limit. Rabbi Yirmeya rules like Rabbi Yose in this lenient sense. -/
namespace Talmud.KeyToTheEnclosure
open Catalog

def paragraph6 : List String := ["או", "דלמא", "הכי", "קאמר", "כל", "שסמוך", "לעיר", "בין", "דאית", "ליה", "פותחת", "בין", "דלית", "ליה", "פותחת", "ואתא", "ר'", "יוסי", "למימר", "אפי'", "בתוך", "תחום", "שבת", "ודוקא", "דאית", "ליה", "פותחת", "אבל", "לית", "ליה", "פותחת", "אפילו", "סמוך", "לעיר", "נמי", "לא"]
def paragraph7 : List String := ["ת\"ש", "מדקתני", "ר'", "יוסי", "אומר", "כל", "שנכנסין", "לו", "בפותחת", "ואפילו", "בתוך", "תחום", "שבת", "ש\"מ", "רבי", "יוסי", "תרתי", "לקולא", "קאמר", "ש\"מ", "אמר", "רב", "סלא", "אמר", "רבי", "ירמיה", "הלכה", "כרבי", "יוסי", "להקל:"]

def words : List String := paragraph6 ++ paragraph7
abbrev enclosure (twoLeniencies nearCity hasKey : Bool) := hasKey || (twoLeniencies && nearCity)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 39).take 3 = ["יוסי", "אומר", "כל"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 60).take 2 = ["רבי", "ירמיה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-salla» then decide ((paragraph7.drop 21).take 2 = ["רב", "סלא"]) else
  false

theorem textualCase (n k : Bool) :
    (participant «rav-salla» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 27).take 9 = ["אבל", "לית", "ליה", "פותחת", "אפילו", "סמוך", "לעיר", "נמי", "לא"]) ∧
    (enclosure false n k = true ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases n <;> cases k <;> decide

theorem consequence  :
    (participant «rav-salla» = true) ∧
    ((inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 50).take 5 = ["רבי", "יוסי", "תרתי", "לקולא", "קאמר"]) ∧
    (enclosure true true false = true ∧ enclosure true false true = true ∧ enclosure true false false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KeyToTheEnclosure
