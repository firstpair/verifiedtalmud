import VerifiedTalmud.Catalog
/-! 25b:3, 25b:6–7, 25b:14–16. Within the two candidate family relationships only the son is treated like the original owner. The Hebrew servant precedent itself depends on the priority that blocks levirate marriage when there is a son. Test that dependence instead of counting the precedent as independent evidence. Assume a field due to leave at Jubilee. Possession by the redeeming priest is insufficient to make it his ancestral estate. Distribution to his fellow priests follows. -/
namespace Talmud.WhoStandsInPlaceOfTheOwner
open Catalog

def paragraph3 : List String := ["(ויקרא", "כז,", "כ)", "לאיש", "אחר", "לאחר", "ולא", "לבן", "אתה", "אומר", "לאחר", "ולא", "לבן", "או", "אינו", "אלא", "לאחר", "ולא", "לאח", "כשהוא", "אומר", "איש", "הרי", "אח", "אמור", "הא", "מה", "אני", "מקיים", "אחר", "ולא", "לבן"]
def paragraph6 : List String := ["ותיפוק", "ליה", "דהכא", "תרתי", "והכא", "חדא"]
def paragraph7 : List String := ["משום", "דעבד", "עברי", "מהאי", "פירכא", "נמי", "הוא", "דנפקא", "ליה", "כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן"]
def paragraph14 : List String := ["גאלה", "אחד", "מן", "הכהנים", "כו':", "תנו", "רבנן", "(ויקרא", "כז,", "כא)", "לכהן", "תהיה", "אחוזתו", "מה", "ת\"ל"]
def paragraph15 : List String := ["מנין", "לשדה", "שיוצא", "לכהנים", "ביובל", "וגאלה", "אחד", "מן", "הכהנים", "מנין", "שלא", "יאמר", "הואיל", "ויוצאה", "לכהן", "הרי", "תחת", "ידי", "ותהא", "שלי", "ודין", "הוא", "בשל", "אחרים", "אני", "זוכה", "בשל", "עצמי", "לא", "כ\"ש"]
def paragraph16 : List String := ["ת\"ל", "אחוזתו", "אחוזה", "שלו", "ואין", "זה", "שלו", "הא", "כיצד", "יוצא", "מתחת", "ידו", "ומתחלקת", "לאחיו", "הכהנים:"]
def context25bp4 : List String := ["ומה", "ראית", "לרבות", "את", "הבן", "ולהוציא", "את", "האח", "מרבה", "אני", "הבן", "שכן", "קם", "תחת", "אביו", "ליעידה", "ולעבד", "עברי"]
def context25bp5 : List String := ["אדרבה", "מרבה", "אני", "את", "האח", "שכן", "קם", "תחת", "אחיו", "לייבום", "כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן", "הא", "יש", "בן", "אין", "יבום"]
def words : List String := paragraph3 ++ paragraph6 ++ paragraph7 ++ paragraph14 ++ paragraph15 ++ paragraph16

def otherBuyer (son _brother : Bool) := !son
def levirate (brother son : Bool) := brother && !son
def distributed (dueAtJubilee personal : Bool) := dueAtJubilee && !personal

theorem son (brother : Bool) :
    ((words.drop 5).take 3 = ["לאחר", "ולא", "לבן"] ∧
     (words.drop 19).take 6 = ["כשהוא", "אומר", "איש", "הרי", "אח", "אמור"]) ∧
    (otherBuyer false true = true ∧ otherBuyer true brother = false) := by
  refine ⟨by decide, ?_⟩
  cases brother <;> decide

theorem priority (brother : Bool) :
    ((context25bp4.drop 15).take 3 = ["ליעידה", "ולעבד", "עברי"] ∧
     (context25bp5.drop 17).take 5 = ["הא", "יש", "בן", "אין", "יבום"] ∧
     (words.drop 34).take 4 = ["דהכא", "תרתי", "והכא", "חדא"] ∧
     (words.drop 38).take 9 = ["משום", "דעבד", "עברי", "מהאי", "פירכא", "נמי", "הוא", "דנפקא", "ליה"] ∧
     (words.drop 47).take 7 = ["כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן"]) ∧
    (levirate brother true = false ∧ levirate brother false = brother) := by
  refine ⟨by decide, ?_⟩
  cases brother <;> decide

theorem redeemingPriest (personal : Bool) :
    ((words.drop 64).take 3 = ["לכהן", "תהיה", "אחוזתו"] ∧
     (words.drop 81).take 6 = ["הואיל", "ויוצאה", "לכהן", "הרי", "תחת", "ידי"] ∧
     (words.drop 108).take 6 = ["יוצא", "מתחת", "ידו", "ומתחלקת", "לאחיו", "הכהנים:"]) ∧
    (distributed true personal = true ↔ personal = false) := by
  refine ⟨by decide, ?_⟩
  cases personal <;> decide

end Talmud.WhoStandsInPlaceOfTheOwner
