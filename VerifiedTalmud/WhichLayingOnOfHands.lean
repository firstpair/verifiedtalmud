import VerifiedTalmud.Catalog
/-! 93b:17–18. Reish Lakish asks Rabbi Elazar why he did not limit the discussion to placing hands. This narrows the scope of the challenge from plural spellings but still admits ordination. The spellings are compared within animal offerings, using the two hands specified for Aaron as the precedent. An explicit one would override that default. -/
namespace Talmud.WhichLayingOnOfHands
open Catalog

def paragraph17 : List String := ["לבתר", "דנח", "דעתיה", "אמר", "ליה", "מאי", "טעמא", "לא", "תימא", "לי", "ידיו", "דסמיכה", "קאמרי"]
def paragraph18 : List String := ["בסמיכה", "נמי", "כתיב", "(במדבר", "כז,", "כג)", "ויסמוך", "את", "ידיו", "עליו", "ויצוהו", "סמיכה", "דבהמה", "קאמרי:"]

def words : List String := paragraph17 ++ paragraph18
def context93bp14 : List String := ["ובשתי", "ידים:", "מנא", "הני", "מילי", "אמר", "ריש", "לקיש", "דאמר", "קרא", "(ויקרא", "טז,", "כא)", "וסמך", "אהרן", "את", "שתי", "ידו", "כתיב", "ידו", "וכתיב", "שתי", "זה", "בנה", "אב", "כל", "מקום", "שנאמר", "ידו", "הרי", "כאן", "שתים", "עד", "שיפרט", "לך", "הכתוב", "אחת"]
def context93bp15 : List String := ["אזל", "רבי", "אלעזר", "אמרה", "להא", "שמעתא", "בבי", "מדרשא", "ולא", "אמרה", "משמיה", "דריש", "לקיש", "שמע", "ריש", "לקיש", "ואיקפד", "אמר", "ליה", "אי", "סלקא", "דעתך", "כל", "היכא", "דכתיב", "ידו", "תרתי", "נינהו", "למה", "לי", "למכתב", "ידיו", "ידיו"]
def context93bp16 : List String := ["אקשי", "ליה", "עשרים", "וארבע", "ידיו", "(ויקרא", "ז,", "ל)", "ידיו", "תביאנה", "(דברים", "לג,", "ז)", "ידיו", "רב", "לו", "(בראשית", "מח,", "יד)", "שכל", "את", "ידיו", "אישתיק"]
inductive Context where
  | other | ordination | animal
  deriving DecidableEq
def relevant (narrow : Bool) (c : Context) := c == .animal || (!narrow && c == .ordination)
def hands (one : Bool) : Nat := if one then 1 else 2
def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((context93bp14.drop 5).take 3 = ["אמר", "ריש", "לקיש"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((context93bp15.drop 1).take 2 = ["רבי", "אלעזר"]) else
  if p = «aaron» then decide ((context93bp14.drop 13).take 2 = ["וסמך", "אהרן"]) else
  false

theorem textualCase (c : Context) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 5).take 8 = ["מאי", "טעמא", "לא", "תימא", "לי", "ידיו", "דסמיכה", "קאמרי"]) ∧
    (((context93bp15.drop 28).take 5 = ["למה", "לי", "למכתב", "ידיו", "ידיו"] ∧ (context93bp16.drop 0).take 5 = ["אקשי", "ליה", "עשרים", "וארבע", "ידיו"]) ∧ (relevant false c = true ↔ c ≠ .other)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Context) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «aaron» = true ∧
     (words.drop 13).take 3 = ["בסמיכה", "נמי", "כתיב"] ∧
     (words.drop 19).take 8 = ["ויסמוך", "את", "ידיו", "עליו", "ויצוהו", "סמיכה", "דבהמה", "קאמרי:"]) ∧
    (((context93bp14.drop 18).take 4 = ["כתיב", "ידו", "וכתיב", "שתי"]) ∧ ((relevant false c ≠ relevant true c ↔ c = .ordination) ∧ (relevant true c = true → hands false = 2 ∧ hands true = 1))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.WhichLayingOnOfHands
