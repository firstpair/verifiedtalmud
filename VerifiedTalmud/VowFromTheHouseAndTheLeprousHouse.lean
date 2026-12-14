import VerifiedTalmud.Catalog
/-! 56b:9–10. The first flag records standing inside the doorway; the second standing under the lintel. Rav Mari objects from the priest who must leave the house entirely before quarantining it. The priest should stand beside the lintel, but the verse validates the quarantine from any place. -/
namespace Talmud.VowFromTheHouseAndTheLeprousHouse
open Catalog

def paragraph9 : List String := ["הנודר", "מן", "הבית", "אינו", "אסור", "אלא", "מן", "האגף", "ולפנים:", "אבל", "מן", "האגף", "ולחוץ", "לא", "מתיב", "רב", "מרי", "(ויקרא", "יד,", "לח)", "ויצא", "הכהן", "מן", "הבית", "יכול", "ילך", "לביתו", "ויסגיר", "ת\"ל", "(ויקרא", "יד,", "לח)", "אל", "פתח", "הבית", "אי", "אל", "פתח", "הבית", "יכול", "יעמוד", "תחת", "המשקוף", "ויסגיר", "תלמוד", "לומר", "מן", "הבית", "עד", "שיצא", "מן", "הבית", "כולו"]
def paragraph10 : List String := ["הא", "כיצד", "עומד", "בצד", "המשקוף", "ויסגיר", "ומנין", "שאם", "הלך", "לביתו", "והסגיר", "או", "שעמד", "תחת", "השקוף", "והסגיר", "שהסגירו", "מוסגר", "ת\"ל", "(ויקרא", "יד,", "לח)", "והסגיר", "את", "הבית", "מכל", "מקום", "שאני", "גבי", "בית", "דכתיב", "מן", "הבית", "עד", "שיצא", "מן", "הבית", "כולו:"]

def words : List String := paragraph9 ++ paragraph10
abbrev vowForbids (insideDoorway underLintel : Bool) := insideDoorway && !underLintel
abbrev quarantineValid (properPlace anyPlace : Bool) := properPlace || anyPlace

def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-rachel» then decide ((words.drop 14).take 3 = ["מתיב", "רב", "מרי"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 3).take 5 = ["אינו", "אסור", "אלא", "מן", "האגף"]) ∧
    (vowForbids false u = false ∧ vowForbids true false = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 75).take 5 = ["והסגיר", "את", "הבית", "מכל", "מקום"]) ∧
    (quarantineValid p true = true ∧ quarantineValid false false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.VowFromTheHouseAndTheLeprousHouse
