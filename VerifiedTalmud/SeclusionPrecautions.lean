import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 81b:11–12. A true flag marks one who adopts the stringency Abaye and Rav Sheshet practised. Count four pairs of women and then the woman with a young girl. -/
namespace Talmud.SeclusionPrecautions
open Catalog

def paragraph11 : List String := ["אפילו", "עם", "בהמה", "אביי", "מכלליה", "מכולה", "דברא", "רב", "ששת", "מעבר", "ליה", "מצרא", "רב", "חנן", "מנהרדעא", "איקלע", "לרב", "כהנא", "לפום", "נהרא", "חזייה", "דיתיב", "וקא", "גרס", "וקיימא", "בהמה", "קמיה", "אמר", "ליה", "לא", "סבר", "לה", "מר", "אפילו", "עם", "בהמה", "אמר", "ליה", "לאו", "אדעתאי"]
def paragraph12 : List String := ["אמר", "רבא", "מתייחד", "אדם", "עם", "שתי", "יבמות", "ועם", "שתי", "צרות", "עם", "אשה", "וחמותה", "עם", "אשה", "ובת", "בעלה", "עם", "אשה", "ותינוקת", "שיודעת", "טעם", "ביאה", "ואין", "מוסרת", "עצמה", "לביאה"]

def words : List String := paragraph11 ++ paragraph12
abbrev avoids (strict : Bool) := strict

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 3).take 1 = ["אביי"]) else
  if p = «rav-sheshet» then decide ((words.drop 8).take 1 = ["ששת"]) else
  if p = «rava» then decide ((words.drop 40).take 2 = ["אמר", "רבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-hanan-of-nehardea» then decide ((paragraph11.drop 12).take 3 = ["רב", "חנן", "מנהרדעא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((paragraph11.drop 16).take 2 = ["לרב", "כהנא"]) else
  false

theorem textualCase (s : Bool) :
    (participant «rav-hanan-of-nehardea» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אפילו", "עם", "בהמה"]) ∧
    (avoids s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Nat) :
    (participant «rav-hanan-of-nehardea» = true ∧
     participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «abaye» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 13 = ["עם", "שתי", "יבמות", "ועם", "שתי", "צרות", "עם", "אשה", "וחמותה", "עם", "אשה", "ובת", "בעלה"] ∧
     (words.drop 57).take 6 = ["עם", "אשה", "ותינוקת", "שיודעת", "טעם", "ביאה"]) ∧
    (a = 4 → b = 1 → a + b = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SeclusionPrecautions
