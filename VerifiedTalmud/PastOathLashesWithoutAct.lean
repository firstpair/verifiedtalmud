import VerifiedTalmud.Catalog
/-! 3b:2–5. The flags record whether the ruling follows Rabbi Yishmael and whether the oath concerns the past. He exempts such an oath from an offering, while Rava’s reading of false oath as like a vain oath still brings lashes. The flags record whether the transgression involves an action and whether the ruling follows Rabbi Yishmael. He flogs even for a prohibition without an action; others flog only where there is an action. -/
namespace Talmud.PastOathLashesWithoutAct
open Catalog

def paragraph2 : List String := ["לעולם", "ר'", "ישמעאל", "וכי", "לא", "מחייב", "רבי", "ישמעאל", "לשעבר", "קרבן", "אבל", "מלקות", "חיובי", "מחייב"]
def paragraph3 : List String := ["וכדרבא", "דאמר", "רבא", "בפירוש", "ריבתה", "תורה", "שבועת", "שקר", "דומיא", "דשבועת", "שוא", "מה", "שוא", "לשעבר", "אף", "שקר", "נמי", "לשעבר"]
def paragraph4 : List String := ["בשלמא", "אכלתי", "ולא", "אכלתי", "כדרבא", "שלא", "אוכל", "ואכל", "נמי", "לאו", "שיש", "בו", "מעשה", "הוא", "אלא", "אוכל", "ולא", "אכל", "אמאי", "לאו", "שאין", "בו", "מעשה", "הוא"]
def paragraph5 : List String := ["קסבר", "רבי", "ישמעאל", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev offeringFor (ishmaelView past : Bool) := !(ishmaelView && past)
abbrev lashes (involvesAction ishmaelView : Bool) := involvesAction || ishmaelView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  if p = «rava» then decide ((words.drop 15).take 2 = ["דאמר", "רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 11 = ["וכי", "לא", "מחייב", "רבי", "ישמעאל", "לשעבר", "קרבן", "אבל", "מלקות", "חיובי", "מחייב"]) ∧
    (offeringFor true p = !p ∧ offeringFor false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rava» = true ∧
     (words.drop 56).take 9 = ["קסבר", "רבי", "ישמעאל", "לאו", "שאין", "בו", "מעשה", "לוקין", "עליו"]) ∧
    (lashes a true = true ∧ lashes a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PastOathLashesWithoutAct
