import VerifiedTalmud.Catalog
/-! 111a:7. The flags record foreknowledge of the visit and honor for the Sabbath. The reply points to the second. Split the three seahs into three parts for illustration. -/
namespace Talmud.ThreeSeahsForGuest
open Catalog

def words : List String := ["רבה", "בר", "רב", "הונא", "אקלע", "לבי", "רבה", "בר", "רב", "נחמן", "אייתי", "לקמיה", "תלת", "סאוי", "טחאי", "אמר", "להו", "מי", "הוה", "ידעיתו", "דאתינא", "אמרו", "ליה", "מי", "עדיפת", "לן", "מינה", "דכתיב", "(ישעיהו", "נח,", "יג)", "וקראת", "לשבת", "עונג"]

abbrev prepared (knew sabbath : Bool) := knew || sabbath

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 0).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «rebbi-abba-b-rav-nahman» then decide ((words.drop 6).take 4 = ["רבה", "בר", "רב", "נחמן"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rebbi-abba-b-rav-nahman» = true ∧
     (words.drop 17).take 4 = ["מי", "הוה", "ידעיתו", "דאתינא"] ∧
     (words.drop 23).take 4 = ["מי", "עדיפת", "לן", "מינה"]) ∧
    (prepared false s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b c : Nat) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «rebbi-abba-b-rav-nahman» = true ∧
     (words.drop 12).take 3 = ["תלת", "סאוי", "טחאי"]) ∧
    (a + b + c = 3 → a = 1 → b = 1 → c = 1) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.ThreeSeahsForGuest
