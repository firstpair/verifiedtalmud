import VerifiedTalmud.Catalog
/-! 115b:5–6. Model only the evidentiary link between the inscription and original contents. Emptying breaks that link. With the label fixed, variation in the evidentiary test exactly tracks emptying. This does not decide the vessel’s legal status. -/
namespace Talmud.AshiJarLabel
open Catalog

def paragraph5 : List String := ["א\"ל", "מר", "קשישא", "בר", "רב", "חסדא", "לרב", "אשי", "ומי", "חיישינן", "שמא", "פינן", "והתנן", "מצא", "כלי", "וכתוב", "עליו", "קו\"ף", "קרבן", "מ\"ם", "מעשר", "דל\"ת", "דמוע", "טי\"ת", "טבל", "תי\"ו", "תרומה", "שבשעת", "הסכנה", "היו", "כותבין", "תי\"ו", "תחת", "תרומה"]
def paragraph6 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "ולא", "חיישינן", "שמא", "פינן", "אימא", "סיפא", "ר'", "יוסי", "אומר", "אפילו", "מצא", "חבית", "וכתוב", "עליה", "תרומה", "הרי", "אלו", "חולין", "שאני", "אומר", "אשתקד", "הוה", "מלא", "תרומה", "ופינה"]

def words : List String := paragraph5 ++ paragraph6
abbrev reliable (label emptied : Bool) := label = true ∧ emptied = false

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 7).take 1 = ["אשי"]) else
  false

theorem textualCase (label emptied : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 13).take 4 = ["מצא", "כלי", "וכתוב", "עליו"] ∧
     (words.drop 58).take 5 = ["אשתקד", "הוה", "מלא", "תרומה", "ופינה"]) ∧
    ((label = true ∧ ¬ reliable label emptied) ↔ label = true ∧ emptied = true) := by
  refine ⟨by decide, ?_⟩
  cases label <;> cases emptied <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 38).take 4 = ["ולא", "חיישינן", "שמא", "פינן"] ∧
     (words.drop 50).take 3 = ["וכתוב", "עליה", "תרומה"]) ∧
    ((reliable true a ↔ reliable true b) ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AshiJarLabel
