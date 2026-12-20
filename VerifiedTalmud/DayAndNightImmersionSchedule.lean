import VerifiedTalmud.Catalog
/-! 29b:1, 29b:12, 29b:13–14. Prepend three clear weeks to five pairs beginning with a week of impurity. Generalize to any number of alternating pairs. Count weeks observed separately from the dispute about whether one final immersion suffices. Use one immersion per relevant daily slot. Nighttime accounts for one possible birth schedule. The separate daytime possibility doubles the weekly count when both are present. Count the third week’s nights within the initial schedule, then only the remaining fifty-nine of the sixty-six nights. Before the twilight adjustment the total is ninety-four. The added immersion is forced by the target. -/
namespace Talmud.DayAndNightImmersionSchedule
open Catalog

def paragraph1 : List String := ["אשה", "שיצתה", "מלאה", "ובאה", "ריקנית", "והביאה", "לפנינו", "שלשה", "שבועין", "טהורין", "ועשרה", "שבועות", "אחד", "טמא", "ואחד", "טהור"]
def paragraph12 : List String := ["שבוע", "שני", "מטבילין", "אותה", "בלילותא", "אימר", "יולדת", "נקבה", "היא", "ביממא", "אימר", "יולדת", "זכר", "בזוב", "היא"]
def paragraph13 : List String := ["שבוע", "שלישי", "מטבילין", "לה", "ביממא", "אימר", "יולדת", "נקבה", "בזוב", "היא"]
def paragraph14 : List String := ["בלילותא", "ב\"ש", "לטעמייהו", "דאמרי", "טבולת", "יום", "ארוך", "בעי", "טבילה"]
def context29bp2 : List String := ["משמשת", "לאור", "שלשים", "וחמש", "ומטבילין", "אותה", "תשעים", "וחמש", "טבילות", "דברי", "ב\"ש", "וב\"ה", "אומרים", "שלשים", "וחמש", "רבי", "יוסי", "בר'", "יהודה", "אומר", "דיה", "לטבילה", "שתהא", "באחרונה"]
def context29bp11 : List String := ["ומטבילין", "אותה", "תשעים", "וחמש", "טבילות", "שבוע", "קמא", "מטבילין", "אותה", "בלילותא", "אימר", "יולדת", "זכר", "היא"]
def context30ap1 : List String := ["מכדי", "ימי", "טהרה", "כמה", "הוו", "שתין", "ושיתא", "דל", "שבוע", "ג'", "דאטבלינן", "לה", "פשו", "להו", "שתין", "נכי", "חדא", "שתין", "נכי", "חדא", "ותלתין", "וה'", "תשעין", "וד'", "הויין", "תשעין", "וחמש", "מאי", "עבידתייהו"]
def context30ap2 : List String := ["אמר", "רב", "ירמיה", "מדפתי", "כגון", "שבאת", "לפנינו", "בין", "השמשות", "דיהבינן", "לה", "טבילה", "יתירתא"]
def words : List String := paragraph1 ++ paragraph12 ++ paragraph13 ++ paragraph14

def sessions (days nights : Bool) : Nat :=
  (if days then 7 else 0) + (if nights then 7 else 0)
def initial (longDay : Bool) :=
  sessions false true + sessions true true + sessions true longDay
def shammaiTotal (twilight : Nat) := initial true + (66-7) + twilight

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-yehudah» then decide ((context29bp2.drop 15).take 4 = ["רבי", "יוסי", "בר'", "יהודה"]) else
  false

theorem alternation (n : Nat) :
    (inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 7).take 9 = ["שלשה", "שבועין", "טהורין", "ועשרה", "שבועות", "אחד", "טמא", "ואחד", "טהור"]) ∧
    ((3+n)*7 + n*7 = 7*(3+2*n) ∧ (3+n)*7 - n*7 = 21 ∧ ((3+n)*7 = 56 ↔ n = 5)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem second (d n : Bool) :
    ((context29bp11.drop 5).take 5 = ["שבוע", "קמא", "מטבילין", "אותה", "בלילותא"] ∧
     (words.drop 16).take 5 = ["שבוע", "שני", "מטבילין", "אותה", "בלילותא"] ∧
     (words.drop 25).take 6 = ["ביממא", "אימר", "יולדת", "זכר", "בזוב", "היא"]) ∧
    (sessions d n = 14 ↔ d = true ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

theorem third (extra : Nat) :
    ((context29bp11.drop 5).take 5 = ["שבוע", "קמא", "מטבילין", "אותה", "בלילותא"] ∧
     (context30ap1.drop 7).take 5 = ["דל", "שבוע", "ג'", "דאטבלינן", "לה"] ∧
     (context30ap2.drop 9).take 4 = ["דיהבינן", "לה", "טבילה", "יתירתא"] ∧
     (words.drop 31).take 5 = ["שבוע", "שלישי", "מטבילין", "לה", "ביממא"] ∧
     (words.drop 41).take 3 = ["בלילותא", "ב\"ש", "לטעמייהו"]) ∧
    (initial false = 28 ∧ initial true = 35 ∧ shammaiTotal 0 = 94 ∧ (shammaiTotal extra = 95 ↔ extra = 1)) := by
  refine ⟨by decide, ?_⟩
  simp [shammaiTotal,initial,sessions] <;> omega

end Talmud.DayAndNightImmersionSchedule
