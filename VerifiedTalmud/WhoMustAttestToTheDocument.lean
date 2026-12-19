import VerifiedTalmud.Catalog
/-! 5a:10–13. Read Shmuel’s question to Rav Huna and the comparison between Rava and Rabba. In the post-instruction answer the risk of reversion keeps the requirement for an ordinary individual agent. The unusual pair of agents is exempt. The woman as her own agent stays in the general agency rule. The husband carrying the document himself removes the stated concern about his own later challenge. -/
namespace Talmud.WhoMustAttestToTheDocument
open Catalog

def paragraph10 : List String := ["אי", "הכי", "חד", "נמי", "גזרה", "שמא", "יחזור", "דבר", "לקלקולו"]
def paragraph11 : List String := ["אי", "הכי", "בי", "תרי", "נמי", "בי", "תרי", "דמייתו", "גיטא", "מילתא", "דלא", "שכיחא", "ומילתא", "דלא", "שכיחא", "לא", "גזור", "בה", "רבנן"]
def paragraph12 : List String := ["והא", "אשה", "דלא", "שכיחא", "ותנן", "האשה", "עצמה", "מביאה", "גיטה", "ובלבד", "שהיא", "עצמה", "צריכה", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "שלא", "תחלוק", "בשליחות"]
def paragraph13 : List String := ["אי", "הכי", "בעל", "נמי", "אלמה", "תניא", "הוא", "עצמו", "שהביא", "גיטו", "אינו", "צריך", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "טעמא", "מאי", "אמור", "רבנן", "צריך", "לומר", "בפני", "נכתב", "ובפני", "נחתם", "דילמא", "אתי", "בעל", "מערער", "ופסיל", "ליה", "השתא", "מינקט", "נקיט", "ליה", "בידיה", "וערעורי", "קא", "מערער", "עליה"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def context5ap8 : List String := ["תא", "שמע", "דבעא", "מיניה", "שמואל", "מרב", "הונא", "שנים", "שהביאו", "גט", "ממדינת", "הים", "צריכין", "שיאמרו", "בפנינו", "נכתב", "ובפנינו", "נחתם", "או", "אין", "צריכין", "אמר", "ליה", "אין", "צריכין", "ומה", "אילו", "יאמרו", "בפנינו", "גרשה", "מי", "לא", "מהימני"]
def context5ap9 : List String := ["לרבא", "ניחא", "לרבה", "קשיא", "הכא", "במאי", "עסקינן", "לאחר", "שלמדו"]
inductive Bearer where
  | single | pair | wife | husband
  deriving DecidableEq
def declareBeforeCourt : Bearer → Bool
  | .single | .wife => true
  | .pair | .husband => false
def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((context5ap8.drop 4).take 1 = ["שמואל"]) else
  if p = «rav-huna» then decide ((context5ap8.drop 5).take 2 = ["מרב", "הונא"]) else
  if p = «rava» then decide ((context5ap9.drop 0).take 1 = ["לרבא"]) else
  if p = «rabbah-b-nachmani» then decide ((context5ap9.drop 2).take 1 = ["לרבה"]) else
  false

theorem textualCase  :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 4).take 5 = ["גזרה", "שמא", "יחזור", "דבר", "לקלקולו"] ∧
     (words.drop 21).take 7 = ["ומילתא", "דלא", "שכיחא", "לא", "גזור", "בה", "רבנן"]) ∧
    (declareBeforeCourt .single = true ∧ declareBeforeCourt .pair = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bearer) :
    ((words.drop 33).take 4 = ["האשה", "עצמה", "מביאה", "גיטה"] ∧
     (words.drop 46).take 3 = ["שלא", "תחלוק", "בשליחות"] ∧
     (words.drop 55).take 4 = ["הוא", "עצמו", "שהביא", "גיטו"] ∧
     (words.drop 87).take 4 = ["וערעורי", "קא", "מערער", "עליה"]) ∧
    (declareBeforeCourt b = true ↔ b = .single ∨ b = .wife) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.WhoMustAttestToTheDocument
