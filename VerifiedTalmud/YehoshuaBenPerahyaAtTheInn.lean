import VerifiedTalmud.Catalog
/-! 107b:12–14. The first flag marks the student’s remark about the innkeeper’s eyes, the second that his teacher had praised the inn (אכסניא), meaning its hospitality. Yehoshua ben Peraḥya, who had fled King Yannai and returned at Shimon ben Shataḥ’s message, banned him for the remark once the praise had been of the inn. The first flag marks one who sinned, the second one who led the many to sin. One who sinned and led the many to sin is not given the chance to repent; one who led no one astray still can. The student is not tagged with a catalog entry here. -/
namespace Talmud.YehoshuaBenPerahyaAtTheInn
open Catalog

def paragraph12 : List String := ["[הוספה", "מחסרונות", "הש\"ס:", "רבי", "יהושע", "בן", "פרחיה", "מאי", "הוא", "כדקטלינהו", "ינאי", "מלכא", "לרבנן", "אזל", "רבי", "יהושע", "בן", "פרחיה", "ויש\"ו", "לאלכסנדריא", "של", "מצרים", "כי", "הוה", "שלמא", "שלח", "לי'", "שמעון", "בן", "שטח", "מני", "ירושלים", "עיר", "הקודש", "ליכי", "אלכסנדרי'", "של", "מצרים", "אחותי", "בעלי", "שרוי", "בתוכך", "ואנכי", "יושבת", "שוממה"]
def paragraph13 : List String := ["קם", "אתא", "ואתרמי", "ליה", "ההוא", "אושפיזא", "עבדו", "ליה", "יקרא", "טובא", "אמר", "כמה", "יפה", "אכסניא", "זו", "אמר", "ליה", "רבי", "עיניה", "טרוטות", "אמר", "ליה", "רשע", "בכך", "אתה", "עוסק", "אפיק", "ארבע", "מאה", "שיפורי", "ושמתיה"]
def paragraph14 : List String := ["אתא", "לקמיה", "כמה", "זמנין", "אמר", "ליה", "קבלן", "לא", "הוי", "קא", "משגח", "ביה", "יומא", "חד", "הוה", "קא", "קרי", "קריאת", "שמע", "אתא", "לקמיה", "סבר", "לקבולי", "אחוי", "ליה", "בידיה", "הוא", "סבר", "מידחא", "דחי", "ליה", "אזל", "זקף", "לבינתא", "והשתחוה", "לה", "אמר", "ליה", "הדר", "בך", "אמר", "ליה", "כך", "מקובלני", "ממך", "כל", "החוטא", "ומחטיא", "את", "הרבים", "אין", "מספיקין", "בידו", "לעשות", "תשובה", "ואמר", "מר", "יש\"ו", "כישף", "והסית", "והדיח", "את", "ישראל:]"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev banned (spokeOfHerEyes teacherPraisedInn : Bool) : Bool := spokeOfHerEyes && teacherPraisedInn
abbrev canRepent (sinned misledMany : Bool) : Bool := !(sinned && misledMany)

def inPassage (p : Person) : Bool :=
  if p = «yehoshua-b-perachya» then decide ((words.drop 4).take 3 = ["יהושע", "בן", "פרחיה"]) else
  if p = «yannai» then decide ((words.drop 10).take 2 = ["ינאי", "מלכא"]) else
  if p = «shimon-b-shetach» then decide ((words.drop 27).take 3 = ["שמעון", "בן", "שטח"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «yehoshua-b-perachya» = true ∧
     inPassage «yannai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 65).take 6 = ["אמר", "ליה", "רשע", "בכך", "אתה", "עוסק"]) ∧
    (banned s true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «yehoshua-b-perachya» = true ∧
     inPassage «yannai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 121).take 10 = ["כל", "החוטא", "ומחטיא", "את", "הרבים", "אין", "מספיקין", "בידו", "לעשות", "תשובה"]) ∧
    (canRepent true true = false ∧ canRepent s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.YehoshuaBenPerahyaAtTheInn
