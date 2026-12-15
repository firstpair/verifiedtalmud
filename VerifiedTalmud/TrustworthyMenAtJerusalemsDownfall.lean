import VerifiedTalmud.Catalog
/-! 14a:15–16. The flags mark having a “garment”, knowledge that covers people like a garment, and being trustworthy. They tell a man “you have a garment, be our ruler”; Rav Ketina reads this as showing that they trusted him. The flags mark having bread and having a garment. He swears that in his house there is neither, so he will not be a healer and not be made ruler; lacking either, he refuses. -/
namespace Talmud.TrustworthyMenAtJerusalemsDownfall
open Catalog

def paragraph15 : List String := ["אמר", "רב", "קטינא", "אפי'", "בשעת", "כשלונה", "של", "ירושלים", "לא", "פסקו", "מהם", "בעלי", "אמנה", "שנא'", "(ישעיהו", "ג,", "ו)", "כי", "יתפש", "איש", "באחיו", "בית", "אביו", "(לאמר)", "שמלה", "לך", "קצין", "תהיה", "לנו", "דברים", "שבני", "אדם", "מתכסין", "כשמלה", "ישנן", "תחת", "ידך"]
def paragraph16 : List String := ["(ישעיהו", "ג,", "ו)", "והמכשלה", "הזאת", "מאי", "והמכשלה", "הזאת", "דברים", "שאין", "בני", "אדם", "עומדין", "עליהן", "אא\"כ", "נכשל", "בהן", "ישנן", "תחת", "ידך", "(ישעיהו", "ג,", "ז)", "ישא", "ביום", "ההוא", "לאמר", "לא", "אהיה", "חובש", "ובביתי", "אין", "לחם", "ואין", "שמלה", "לא", "תשימוני", "קצין", "עם", "ישא", "אין", "ישא", "אלא", "לשון", "שבועה", "שנאמר", "(שמות", "כ,", "ו)", "לא", "תשא", "את", "שם", "ה'", "אלהיך", "לא", "אהיה", "חובש", "לא", "הייתי", "מחובשי", "בית", "המדרש", "ובביתי", "אין", "לחם", "ואין", "שמלה", "שאין", "בידי", "לא", "מקרא", "ולא", "משנה", "ולא", "גמרא"]

def words : List String := paragraph15 ++ paragraph16
abbrev offeredRule (hasGarment trustworthy : Bool) := hasGarment && trustworthy
abbrev acceptsRule (hasBread hasGarment : Bool) := hasBread && hasGarment

def inPassage (p : Person) : Bool :=
  if p = «rav-ketina» then decide ((words.drop 1).take 2 = ["רב", "קטינא"]) else
  false

theorem textualCase (g t : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 3).take 10 = ["אפי'", "בשעת", "כשלונה", "של", "ירושלים", "לא", "פסקו", "מהם", "בעלי", "אמנה"]) ∧
    (offeredRule true true = true ∧ offeredRule false t = false ∧ offeredRule g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases t <;> decide

theorem consequence (b g : Bool) :
    (inPassage «rav-ketina» = true ∧
     (words.drop 67).take 5 = ["ובביתי", "אין", "לחם", "ואין", "שמלה"]) ∧
    (acceptsRule false g = false ∧ acceptsRule b false = false ∧ acceptsRule true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases g <;> decide

end Talmud.TrustworthyMenAtJerusalemsDownfall
