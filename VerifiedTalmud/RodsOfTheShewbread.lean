import VerifiedTalmud.Catalog
/-! 97a:8–11. The first flag marks a labor the service needs, the second one that can be done on Shabbat eve. Rava applies the rule to the rods of the Table. Four middle loaves take three rods each, the upper loaf two, and the lowest none because it rests on the Table. Two arrangements double the count. -/
namespace Talmud.RodsOfTheShewbread
open Catalog

def paragraph8 : List String := ["הדר", "אמר", "רבא", "לאו", "מילתא", "הוא", "דאמרי", "דתנן", "כלל", "אמר", "רבי", "עקיבא", "כל", "מלאכה", "שאפשר", "לה", "לעשותה", "מערב", "שבת", "אינו", "דוחה", "את", "השבת", "והני", "נמי", "אפשר", "דלא", "דחי", "שבת", "עלייהו"]
def paragraph9 : List String := ["טעמא", "מאי", "דלא", "ליעפש", "לחם", "בכי", "האי", "שיעורא", "לא", "מיעפש"]
def paragraph10 : List String := ["כדתניא", "כיצד", "נכנס", "מערב", "שבת", "ושמטן", "ומניחן", "לארכו", "של", "שולחן", "ומוצאי", "שבת", "נכנס", "מגביה", "ראשיה", "של", "חלה", "ומכניס", "קנה", "תחתיה", "וחוזר", "ומגביה", "ראשיה", "של", "חלה", "ומכניס", "קנה", "תחתיה"]
def paragraph11 : List String := ["ארבעה", "חלות", "צריכות", "שלשה", "שלשה", "קנים", "העליונה", "אינה", "צריכה", "אלא", "שנים", "לפי", "שאין", "עליה", "משאוי", "התחתונה", "אינה", "צריכה", "כל", "עיקר", "לפי", "שמונחת", "על", "טהרו", "של", "שולחן"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
abbrev overridesShabbat (needed possibleBefore : Bool) := needed && !possibleBefore
abbrev rodsPerArrangement (middle perMiddle upper lower : Nat) := middle * perMiddle + upper + lower

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["הדר", "אמר", "רבא"]) else
  if p = «rabbi-akiva» then decide ((words.drop 9).take 3 = ["אמר", "רבי", "עקיבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 12).take 11 = ["כל", "מלאכה", "שאפשר", "לה", "לעשותה", "מערב", "שבת", "אינו", "דוחה", "את", "השבת"]) ∧
    (overridesShabbat n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 68).take 11 = ["ארבעה", "חלות", "צריכות", "שלשה", "שלשה", "קנים", "העליונה", "אינה", "צריכה", "אלא", "שנים"]) ∧
    (rodsPerArrangement 4 3 2 0 = 14 ∧ 2 * rodsPerArrangement 4 3 2 0 = 28) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RodsOfTheShewbread
