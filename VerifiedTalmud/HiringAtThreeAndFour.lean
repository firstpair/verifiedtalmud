import VerifiedTalmud.Catalog
/-! 76a:1–11. Distinguish withdrawal, which disadvantages the party backing out, from misleading fellow workers. If the agent personally hires at four and recovers only the benefit of three, he bears one. Merely identifying the employer as payer creates no such personal undertaking. Group the four grounds for grievance separately from the wage. Assume workers seek the higher rate. Trusting the quotation or appealing directly to the offer gives four either way for a high quote, but the reverse case distinguishes the two readings left under inquiry. -/
namespace Talmud.HiringAtThreeAndFour
open Catalog

def paragraph1 : List String := ["אם", "בעל", "הבית", "חוזר", "בו", "ידו", "על", "התחתונה", "כל", "המשנה", "ידו", "על", "התחתונה", "וכל", "החוזר", "בו", "ידו", "על", "התחתונה"]
def paragraph2 : List String := ["גמ׳", "חזרו", "זה", "בזה", "לא", "קתני", "אלא", "הטעו", "זה", "את", "זה", "דאטעו", "פועלים", "אהדדי", "היכי", "דמי", "דאמר", "ליה", "בעל", "הבית", "זיל", "אוגר", "לי", "פועלים", "ואזל", "איהו", "ואטעינהו"]
def paragraph3 : List String := ["היכי", "דמי", "אי", "דאמר", "ליה", "בעל", "הבית", "בארבעה", "ואזיל", "איהו", "אמר", "להו", "בתלתא", "תרעומת", "מאי", "עבידתיה", "סבור", "וקביל", "אי", "דאמר", "ליה", "בעל", "הבית", "בתלתא", "ואזיל", "איהו", "אמר", "להו", "בארבעה", "ה\"ד", "אי", "דאמר", "להו", "שכרכם", "עלי", "נתיב", "להו", "מדידיה"]
def paragraph4 : List String := ["דתניא", "השוכר", "את", "הפועל", "לעשות", "בשלו", "והראהו", "בשל", "חבירו", "נותן", "לו", "שכרו", "משלם", "וחוזר", "ונוטל", "מבעל", "הבית", "מה", "שההנהו"]
def paragraph5 : List String := ["לא", "צריכא", "דאמר", "להו", "שכרכם", "על", "בעל", "הבית"]
def paragraph6 : List String := ["ולחזי", "פועלים", "היכי", "מיתגרי", "לא", "צריכא", "דאיכא", "דמגר", "בארבעה", "ואיכא", "דמתגר", "בתלתא", "דאמרו", "ליה", "אי", "לאו", "דאמרת", "לן", "בארבעה", "טרחינן", "ומתגרינן", "בארבעה"]
def paragraph7 : List String := ["איבעית", "אימא", "הכא", "בבעל", "הבית", "עסקינן", "דאמרו", "ליה", "אי", "לאו", "דאמרת", "לן", "בארבעה", "הוה", "זילא", "בן", "מילתא", "לאתגורי"]
def paragraph8 : List String := ["איבעית", "אימא", "לעולם", "בפועלים", "עסקינן", "דאמרי", "ליה", "כיון", "דאמרת", "לן", "בארבעה", "טרחינן", "ועבדינן", "לך", "עבידתא", "שפירתא", "וליחזי", "עבידתייהו", "בריפקא", "ריפקא", "נמי", "מידע", "ידע", "דמלי", "מיא", "ולא", "ידיע"]
def paragraph9 : List String := ["איבעית", "אימא", "לעולם", "דאמר", "ליה", "בעל", "הבית", "בארבעה", "ואזל", "איהו", "אמר", "להו", "בתלתא", "ודקאמרת", "סבור", "וקביל", "דאמרי", "ליה", "לית", "לך", "(משלי", "ג,", "כז)", "אל", "תמנע", "טוב", "מבעליו"]
def paragraph10 : List String := ["פשיטא", "אי", "אמר", "ליה", "בעל", "הבית", "בתלתא", "ואזל", "איהו", "א\"ל", "בארבעה", "ואמרי", "ליה", "כמו", "שאמר", "בעל", "הבית", "דעתייהו", "אעילויא"]
def paragraph11 : List String := ["אלא", "אי", "א\"ל", "בעל", "הבית", "בארבעה", "ואזל", "איהו", "אמר", "להו", "בתלתא", "ואמרי", "כמה", "שאמר", "בעל", "הבית", "מאי", "אדיבורא", "דידיה", "קא", "סמכי", "דאמרי", "ליה", "מהימנת", "לן", "דהכי", "אמר", "בעל", "הבית", "או", "דילמא", "אדיבורא", "דבעל", "הבית", "קא", "סמכי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph11
def liability (personal : Bool) (promise benefit : Nat) :=
  if personal then promise - benefit else 0
def complaint (lostMarket dignity hiddenWork withheld : Bool) :=
  lostMarket || dignity || hiddenWork || withheld
def appeal (trustAgent : Bool) (quote offer : Nat) :=
  if trustAgent then quote else max quote offer

theorem textualCase (w : Nat) :
    ((words.drop 0).take 8 = ["אם", "בעל", "הבית", "חוזר", "בו", "ידו", "על", "התחתונה"] ∧
     (words.drop 26).take 4 = ["הטעו", "זה", "את", "זה"] ∧
     (words.drop 76).take 5 = ["אי", "דאמר", "להו", "שכרכם", "עלי"] ∧
     (words.drop 98).take 5 = ["ונוטל", "מבעל", "הבית", "מה", "שההנהו"] ∧
     (words.drop 107).take 4 = ["שכרכם", "על", "בעל", "הבית"]) ∧
    (liability true (w+1) w = 1 ∧ liability false (w+1) w = 0) := by
  refine ⟨by decide, ?_⟩
  simp [liability]

theorem consequence (l d h a : Bool) :
    ((words.drop 130).take 3 = ["טרחינן", "ומתגרינן", "בארבעה"] ∧
     (words.drop 146).take 4 = ["הוה", "זילא", "בן", "מילתא"] ∧
     (words.drop 174).take 4 = ["דמלי", "מיא", "ולא", "ידיע"] ∧
     (words.drop 201).take 4 = ["אל", "תמנע", "טוב", "מבעליו"] ∧
     (words.drop 222).take 2 = ["דעתייהו", "אעילויא"] ∧
     (words.drop 253).take 7 = ["או", "דילמא", "אדיבורא", "דבעל", "הבית", "קא", "סמכי"]) ∧
    (complaint l d h true = true ∧ appeal a 4 3 = 4 ∧ (appeal a 3 4 = 3 ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases d <;> cases h <;> cases a <;> decide

end Talmud.HiringAtThreeAndFour
