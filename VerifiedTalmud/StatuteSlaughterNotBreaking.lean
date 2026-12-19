import VerifiedTalmud.Catalog
/-! 24a:1–8. Slaughter only. Breaking only. -/
namespace Talmud.StatuteSlaughterNotBreaking
open Catalog

def paragraph1 : List String := ["אמר", "קרא", "ושחט", "וחוקה", "בשחיטה", "אין", "בעריפה", "לא"]
def paragraph2 : List String := ["וכל", "היכא", "דכתיב", "ביה", "חוקה", "לא", "דרשינן", "ק\"ו", "והא", "גבי", "יום", "הכפורים", "דכתיב", "ביה", "חוקה", "ותניא", "(ויקרא", "טז,", "ט)", "ועשהו", "חטאת", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]
def paragraph3 : List String := ["שיכול", "והלא", "דין", "הוא", "ומה", "במקום", "שלא", "קדש", "הגורל", "קדש", "השם", "מקום", "שקדש", "הגורל", "אינו", "דין", "שקדש", "השם", "ת\"ל", "ועשהו", "חטאת", "הגורל", "עושה", "חטאת", "ואין", "השם", "עושה", "חטאת"]
def paragraph4 : List String := ["טעמא", "דכתב", "רחמנא", "ועשהו", "חטאת", "הא", "לאו", "הכי", "דרשינן", "ק\"ו"]
def paragraph5 : List String := ["מיעט", "רחמנא", "גבי", "עגלה", "הערופה", "זאת", "בעריפה", "ואין", "אחרת", "בעריפה"]
def paragraph6 : List String := ["ותהא", "עגלה", "כשרה", "בשחיטה", "מק\"ו", "ומה", "פרה", "שלא", "הוכשרה", "בעריפה", "כשרה", "בשחיטה", "עגלה", "שכשרה", "בעריפה", "אינו", "דין", "שהוכשרה", "בשחיטה", "אמר", "קרא", "(דברים", "כא,", "ד)", "וערפו", "העגלה", "בעריפה", "אין", "בשחיטה", "לא:"]
def paragraph7 : List String := ["מתני׳", "כשר", "בכהנים", "פסול", "בלוים", "כשר", "בלוים", "פסול", "בכהנים:"]
def paragraph8 : List String := ["גמ׳", "ת\"ר", "כהנים", "במומין", "פסולים", "בשנים", "כשרים", "לוים", "במומין", "כשרים", "בשנים", "פסולים", "נמצא", "כשר", "בכהנים", "פסול", "בלוים", "כשר", "בלוים", "פסול", "בכהנים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev slaughter5218 : Bool := false

theorem textualCase  :
    ((words.drop 4).take 4 = ["בשחיטה", "אין", "בעריפה", "לא"]) ∧
    (slaughter5218 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 108).take 6 = ["וערפו", "העגלה", "בעריפה", "אין", "בשחיטה", "לא:"]) ∧
    (slaughter5218 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StatuteSlaughterNotBreaking
