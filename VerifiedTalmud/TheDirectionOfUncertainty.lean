import VerifiedTalmud.Catalog
/-! 35b:6, 35b:14–17. In Rabbi Abba bar Memel’s question to Rabbi Ḥiyya bar Abba about Sumakhos, take the firm assertion and categorical denial literally. Two certainties require both readings. Following Rav Pappa’s objection the revised reading groups cases by the number of confident speakers. This preserves the mixed pair under reversal and separates it from two certainties. -/
namespace Talmud.TheDirectionOfUncertainty
open Catalog

def paragraph6 : List String := ["וממאי", "דמתני'", "בברי", "וברי", "הוא", "דקתני", "זה", "אומר", "שורך", "הזיק", "וזה", "אומר", "לא", "כי"]
def paragraph14 : List String := ["ואמר", "סומכוס", "אפי'", "בהא", "דאיצטריך", "לאשמועינן", "דלא"]
def paragraph15 : List String := ["לא", "סיפא", "ניזק", "שמא", "ומזיק", "ברי", "רישא", "ניזק", "ברי", "ומזיק", "שמא"]
def paragraph16 : List String := ["והא", "לא", "דמיא", "רישא", "לסיפא"]
def paragraph17 : List String := ["אמרי", "ברי", "ושמא", "שמא", "וברי", "חד", "מילתא", "היא", "ברי", "וברי", "שמא", "וברי", "תרי", "מילי", "נינהו:"]
def context35bp5 : List String := ["א\"ל", "ר'", "אבא", "בר", "ממל", "לר'", "חייא", "בר", "אבא", "אמר", "סומכוס", "אפילו", "ברי", "וברי", "א\"ל", "אין", "אמר", "סומכוס", "אפילו", "ברי", "וברי"]
def context35bp7 : List String := ["מתקיף", "לה", "רב", "פפא", "מדרישא", "ברי", "וברי", "סיפא", "נמי", "ברי", "וברי"]
def words : List String := paragraph6 ++ paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17

def certainties (plaintiff defendant : Bool) : Nat :=
  (if plaintiff then 1 else 0) + (if defendant then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((context35bp5.drop 0).take 5 = ["א\"ל", "ר'", "אבא", "בר", "ממל"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context35bp5.drop 5).take 4 = ["לר'", "חייא", "בר", "אבא"]) else
  if p = «rav-pappa» then decide ((context35bp7.drop 0).take 4 = ["מתקיף", "לה", "רב", "פפא"]) else
  if p = «sumkhos» then decide ((words.drop 14).take 2 = ["ואמר", "סומכוס"]) else
  false

theorem contradiction (assertive categorical : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «sumkhos» = true ∧
     (words.drop 1).take 13 = ["דמתני'", "בברי", "וברי", "הוא", "דקתני", "זה", "אומר", "שורך", "הזיק", "וזה", "אומר", "לא", "כי"]) ∧
    (certainties assertive categorical = 2 ↔ assertive = true ∧ categorical = true) := by
  refine ⟨by decide, ?_⟩
  cases assertive <;> cases categorical <;> decide

theorem reversal (a b : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 14).take 4 = ["ואמר", "סומכוס", "אפי'", "בהא"] ∧
     (words.drop 22).take 10 = ["סיפא", "ניזק", "שמא", "ומזיק", "ברי", "רישא", "ניזק", "ברי", "ומזיק", "שמא"] ∧
     (words.drop 32).take 5 = ["והא", "לא", "דמיא", "רישא", "לסיפא"] ∧
     (words.drop 38).take 7 = ["ברי", "ושמא", "שמא", "וברי", "חד", "מילתא", "היא"]) ∧
    (certainties a b = certainties b a ∧ (certainties a b = certainties false true ↔ a ≠ b) ∧ certainties true true ≠ certainties false true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.TheDirectionOfUncertainty
