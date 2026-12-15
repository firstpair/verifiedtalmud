import VerifiedTalmud.Catalog
/-! 47a:12–13. The flags mark that peace had come and that Shimon ben Shetaḥ sent for him. He had fled to Alexandria when King Yannai was killing the Sages. He brought out four hundred shofarot and excommunicated him. -/
namespace Talmud.YehoshuaBenPerahyaReturnsFromAlexandria
open Catalog

def paragraph12 : List String := ["יהושע", "בן", "פרחיה", "מאי", "היא", "כדהוה", "קא", "קטיל", "ינאי", "מלכא", "לרבנן", "שמעון", "בן", "שטח", "אטמינהו", "אחתיה", "ר'", "יהושע", "בן", "פרחיה", "אזל", "ערק", "לאלכסנדריא", "של", "מצרים", "כי", "הוה", "שלמא", "שלח", "ליה", "שמעון", "בן", "שטח", "מני", "ירושלים", "עיר", "הקודש", "לך", "אלכסנדריא", "של", "מצרים", "אחותי", "בעלי", "שרוי", "בתוכך", "ואני", "יושבת", "שוממה", "אמר", "ש\"מ", "הוה", "ליה", "שלמא"]
def paragraph13 : List String := ["כי", "אתא", "אקלע", "לההוא", "אושפיזא", "קם", "קמייהו", "ביקרא", "שפיר", "עבדי", "ליה", "יקרא", "טובא", "יתיב", "וקא", "משתבח", "כמה", "נאה", "אכסניא", "זו", "א\"ל", "(אחד", "מתלמידיו)", "רבי", "עיניה", "טרוטות", "א\"ל", "רשע", "בכך", "אתה", "עוסק", "אפיק", "ארבע", "מאה", "שפורי", "ושמתיה", "כל", "יומא", "אתא", "לקמיה", "ולא", "קבליה"]

def words : List String := paragraph12 ++ paragraph13
abbrev returns (peace lettersSent : Bool) : Bool := peace && lettersSent
abbrev shofars : Nat := 400

def inPassage (p : Person) : Bool :=
  if p = «yehoshua-b-perachya» then decide ((words.drop 0).take 3 = ["יהושע", "בן", "פרחיה"]) else
  if p = «yannai» then decide ((words.drop 8).take 1 = ["ינאי"]) else
  if p = «shimon-b-shetach» then decide ((words.drop 11).take 3 = ["שמעון", "בן", "שטח"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «yehoshua-b-perachya» = true ∧
     inPassage «yannai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 25).take 8 = ["כי", "הוה", "שלמא", "שלח", "ליה", "שמעון", "בן", "שטח"]) ∧
    (returns true true = true ∧ returns false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Nat) :
    (inPassage «yehoshua-b-perachya» = true ∧
     inPassage «yannai» = true ∧
     inPassage «shimon-b-shetach» = true ∧
     (words.drop 84).take 5 = ["אפיק", "ארבע", "מאה", "שפורי", "ושמתיה"]) ∧
    (k = 4 → shofars = k * 100) := by
  refine ⟨by decide, ?_⟩
  unfold shofars
  omega

end Talmud.YehoshuaBenPerahyaReturnsFromAlexandria
