import VerifiedTalmud.Catalog
/-! 5a:15. In the exchange after the objection to Rav Anan, distinguish a sin-offering from a burnt-offering. Treat the two exclusions independently to test what the words alone cover. Both exclusions are needed to rule out both categories. The next page supplies two possible distinctions, atonement and obligation. Encode a source applying only on account of atonement and its converse applying only to the voluntary gift. Each possible inference spares one category excluded by the other. -/
namespace Talmud.TwoOfferingsAndTwoSources
open Catalog

def words : List String := ["והא", "מהכא", "נפקא", "מהתם", "נפקא"]
def context5ap14 : List String := ["אלא", "לאו", "הכי", "קאמר", "חוץ", "מן", "המומר", "לנסך", "את", "היין", "ולחלל", "שבתות", "בפרהסיא", "אלמא", "מומר", "לעבודת", "כוכבים", "הוה", "מומר", "לכל", "התורה", "כולה", "ותיובתא", "דרב", "ענן", "תיובתא"]
def context5bp1 : List String := ["(ויקרא", "ד,", "כז)", "מעם", "הארץ", "פרט", "למומר"]
def context5bp4 : List String := ["חדא", "בחטאת", "וחדא", "בעולה", "וצריכי", "דאי", "אשמעינן", "חטאת", "משום", "דלכפרה", "הוא", "אבל", "עולה", "דדורון", "הוא", "אימא", "לקבל", "מיניה", "ואי", "אשמעינן", "עולה", "משום", "דלאו", "חיובא", "הוא", "אבל", "חטאת", "דחיובא", "הוא", "אימא", "לקבל", "מיניה", "צריכא"]


def excluded (sinSource giftSource sinOffering : Bool) := if sinOffering then sinSource else giftSource

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((context5ap14.drop 23).take 2 = ["דרב", "ענן"]) else
  false

theorem independence (h o : Bool) :
    (inPassage «rav-anan» = true ∧
     (context5bp1.drop 3).take 4 = ["מעם", "הארץ", "פרט", "למומר"] ∧
     (context5bp4.drop 0).take 5 = ["חדא", "בחטאת", "וחדא", "בעולה", "וצריכי"] ∧
     (words.drop 0).take 3 = ["והא", "מהכא", "נפקא"]) ∧
    ((excluded h o true = true ∧ excluded h o false = true) ↔ h = true ∧ o = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem countermodels (sinCase : Bool) :
    ((context5bp1.drop 3).take 4 = ["מעם", "הארץ", "פרט", "למומר"] ∧
     (context5bp4.drop 8).take 3 = ["משום", "דלכפרה", "הוא"] ∧
     (context5bp4.drop 21).take 4 = ["משום", "דלאו", "חיובא", "הוא"] ∧
     (words.drop 3).take 2 = ["מהתם", "נפקא"]) ∧
    (excluded true false sinCase ≠ excluded false true sinCase ∧ (excluded true false sinCase = true ↔ sinCase = true)) := by
  refine ⟨by decide, ?_⟩
  cases sinCase <;> decide

end Talmud.TwoOfferingsAndTwoSources
