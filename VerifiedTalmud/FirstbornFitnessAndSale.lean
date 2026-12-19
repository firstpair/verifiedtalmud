import VerifiedTalmud.Catalog
/-! 8a:1–3, 8a:7–8, 8a:13, 8a:16–17. In Temple times require a blemish for the sale in Rav Naḥman’s reply but none for altar use. A single condition cannot serve both clauses. In the alternative version the doubtful status belongs to each holder, who can resist the outside priest’s demand by claiming priesthood. In the group of disqualified consecrated animals, private gain distinguishes firstborn and tithe from the ordinary case. On Abba Yosei ben Dosai’s account of Ben Azzai require Temple time and an unblemished animal. The next reply raises location as a further distinction. -/
namespace Talmud.FirstbornFitnessAndSale
open Catalog

def paragraph1 : List String := ["איתיביה", "בבכור", "נאמר", "לא", "תפדה", "ונמכר", "הוא", "במאי", "עסקינן", "אילימא", "בזמן", "הזה", "אימא", "סיפא", "(במדבר", "יח,", "יז)", "ואת", "דמם", "תזרוק", "על", "המזבח", "בזמן", "הזה", "מי", "איכא", "מזבח", "אלא", "פשיטא", "בזמן", "שבית", "המקדש", "קיים"]
def paragraph2 : List String := ["ובמאי", "אילימא", "בבעל", "מום", "אימא", "סיפא", "ואת", "דמם", "תזרוק", "על", "המזבח", "ואת", "חלבם", "תקטיר", "מי", "חזי", "להקרבה", "אלא", "לאו", "בתם", "וקתני", "נמכר", "הוא", "(אלמא", "אית", "להו", "לכהן", "זכייה", "בגויה)"]
def paragraph3 : List String := ["מידי", "איריא", "רישא", "בבעל", "מום", "סיפא", "בתם"]
def paragraph7 : List String := ["ל\"א", "בזמן", "הזה", "מאי", "איריא", "בכורות", "דהלין", "ספיקות", "אפילו", "דידן", "נמי", "ירעו", "אלא", "פשיטא", "בזמן", "שבית", "המקדש", "קיים", "ואי", "בבעל", "מום", "ירעו", "עד", "שיסתאבו", "הא", "מסואבין", "וקיימין", "אלא", "פשיטא", "בתמין", "(והכי", "הוא", "דלא", "מזבני)", "ודאי"]
def paragraph8 : List String := ["לעולם", "בזמן", "הזה", "מאי", "קשיא", "לך", "אפי'", "דילן", "נמי", "ירעו", "לא", "מצינו", "מדחית", "ליה", "לכהן", "דלא", "אית", "כאן", "ספק", "כהונה", "הני", "ספיקות", "מדחו", "לכהן", "כל", "חד", "וחד", "א\"ל", "לכהן", "דאנא", "כהן", "ואנא", "כהן"]
def paragraph13 : List String := ["דתנן", "כל", "פסולי", "המוקדשין", "נמכרין", "באיטליז", "(ונשחטין", "באיטליז)", "ונשקלין", "בליטרא", "חוץ", "מן", "הבכור", "ומן", "המעשר", "שהנאתן", "לבעלים"]
def paragraph16 : List String := ["במאי", "עסקינן", "אילימא", "בזמן", "הזה", "הא", "דומיא", "דשלמים", "קתני", "אלא", "פשיטא", "בזמן", "שבית", "המקדש", "קיים"]
def paragraph17 : List String := ["ובמאי", "עסקינן", "אילימא", "בבעל", "מום", "הא", "דומיא", "דשלמים", "קתני", "אלא", "לאו", "בתם", "וש\"מ", "אית", "ליה", "לכהן", "זכייה", "בגוויה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph7 ++ paragraph8 ++ paragraph13 ++ paragraph16 ++ paragraph17
def context7bp14 : List String := ["גמ׳", "תנן", "התם", "בכור", "מוכרין", "אותו", "תם", "חי", "ובעל", "מום", "חי", "ושחוט", "ומקדשין", "בו", "האשה", "אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "לא", "שנו", "אלא", "בזמן", "הזה", "הואיל", "ואית", "ליה", "לכהן", "זכייה", "בגוויה", "(הואיל", "ויש", "לכהן", "שותפות", "בו)", "אבל", "בזמן", "שבית", "המקדש", "קיים", "כיון", "דתם", "להקרבה", "הוא", "דקאי", "אין", "מוכרין", "אותו", "תמים", "חי"]
def context7bp15 : List String := ["איתיביה", "רבא", "לרב", "נחמן", "מוכרין", "אותו", "תמים", "חי", "חי", "אין", "שחוט", "לא", "אימת", "אילימא", "בזמן", "הזה", "מי", "איכא", "תם", "שחוט", "אלא", "פשיטא", "בזמן", "שבית", "המקדש", "קיים", "וקתני", "נמי", "מוכרין", "אותו", "תמים", "חי", "(אלמא", "אית", "ליה", "לכהן", "זכייה", "בגוויה)"]
def context7bp16 : List String := ["לא", "לעולם", "בזמן", "הזה", "מי", "קתני", "מוכרין", "אותו", "תמים", "חי", "אין", "שחוט", "לא", "הא", "גופא", "אתא", "לאשמועינן", "דבזמן", "הזה", "נמי", "מוכרין", "אותו", "תמים", "חי"]
def context8ap15 : List String := ["בן", "עזאי", "אומר", "לרבות", "שלמים", "אבא", "יוסי", "בן", "דוסאי", "אומר", "לא", "אמר", "בן", "עזאי", "אלא", "בבכור", "בלבד"]
def context8bp1 : List String := ["אמר", "אביי", "לא", "לעולם", "בתם", "ובבכור", "בחוצה", "לארץ", "ורבי", "שמעון", "היא", "דאמר", "אם", "באו", "תמימין", "יקרבו"]
def reading (saleBlemished altarBlemished : Bool) := saleBlemished && !altarBlemished
def canDemand (claimantDoubt : Bool) := !claimantDoubt
def publicMarket (firstborn tithe : Bool) := !firstborn && !tithe
def likePeace (temple unblemished : Bool) := temple && unblemished
def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((context7bp14.drop 15).take 3 = ["אמר", "רב", "נחמן"]) else
  if p = «rava» then decide ((context7bp15.drop 0).take 4 = ["איתיביה", "רבא", "לרב", "נחמן"]) else
  if p = «shimon-b-azzai» then decide ((context8ap15.drop 0).take 3 = ["בן", "עזאי", "אומר"]) else
  if p = «abba-yose-b-dostai» then decide ((context8ap15.drop 5).take 5 = ["אבא", "יוסי", "בן", "דוסאי", "אומר"]) else
  false

theorem splitCases (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 5 = ["בזמן", "הזה", "מי", "איכא", "מזבח"] ∧
     (words.drop 47).take 3 = ["מי", "חזי", "להקרבה"] ∧
     (words.drop 64).take 5 = ["רישא", "בבעל", "מום", "סיפא", "בתם"]) ∧
    (((context7bp16.drop 17).take 7 = ["דבזמן", "הזה", "נמי", "מוכרין", "אותו", "תמים", "חי"]) ∧ (reading b b = false ∧ reading true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem doubtfulPriest  :
    ((words.drop 77).take 4 = ["אפילו", "דידן", "נמי", "ירעו"] ∧
     (words.drop 133).take 4 = ["דאנא", "כהן", "ואנא", "כהן"]) ∧
    (canDemand false ≠ canDemand true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem market  :
    ((words.drop 147).take 5 = ["חוץ", "מן", "הבכור", "ומן", "המעשר"]) ∧
    (publicMarket true false = false ∧ publicMarket false true = false ∧ publicMarket false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem comparison (t u : Bool) :
    (inPassage «shimon-b-azzai» = true ∧
     inPassage «abba-yose-b-dostai» = true ∧
     (words.drop 159).take 4 = ["הא", "דומיא", "דשלמים", "קתני"] ∧
     (words.drop 178).take 4 = ["אלא", "לאו", "בתם", "וש\"מ"]) ∧
    (((context8bp1.drop 5).take 3 = ["ובבכור", "בחוצה", "לארץ"]) ∧ (likePeace t u = true ↔ t = true ∧ u = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases t <;> cases u <;> decide

end Talmud.FirstbornFitnessAndSale
