import VerifiedTalmud.Catalog
/-! 24a:6–8. The first flag says an animal nurses only its own young, the second that both were slaughtered on one day; only then is the young surely its offspring. The flag says the animal had given birth before. רשב"ג of this baraita is taken as Rabban Shimon ben Gamliel (II); he does not fear it unless she had young before. -/
namespace Talmud.NursingAnothersYoungAndLashes
open Catalog

def paragraph6 : List String := ["איבעיא", "להו", "דבר", "בחזקתו", "דקאמר", "רשב\"ג", "דאינה", "מרחמת", "אלא", "אם", "כן", "יולדת", "הא", "היכא", "דאוליד", "חיישינן", "לרחומי", "או", "דלמא", "דידה", "מרחמא", "דלא", "דידה", "לא", "מרחמא", "ליה"]
def paragraph7 : List String := ["למאי", "נפקא", "מינה", "למלקא", "עלה", "משום", "אותו", "ואת", "בנו", "אי", "אמרת", "דידה", "מרחמא", "דלא", "דידה", "לא", "מרחמא", "לקי", "ואי", "אמרת", "דלא", "דידה", "נמי", "מרחמא", "לא", "לקי"]
def paragraph8 : List String := ["מאי", "ת\"ש", "רשב\"ג", "אומר", "הלוקח", "בהמה", "מן", "העובד", "כוכבים", "אינו", "חושש", "שמא", "בנה", "של", "אחרת", "היה", "מי", "קתני", "הוא", "היה", "קתני", "ה\"ק", "אינו", "חושש", "שמא", "בנה", "של", "אחרת", "אלא", "א\"כ", "היה", "לה", "ולד", "מעיקרא"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev lashes (nursesOnlyOwn slaughteredBoth : Bool) : Bool := nursesOnlyOwn && slaughteredBoth
abbrev worries (p : Person) (hadYoungBefore : Bool) : Bool := decide (p = «rabban-shimon-b-gamliel-(ii)») && hadYoungBefore

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 5).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 26).take 9 = ["למאי", "נפקא", "מינה", "למלקא", "עלה", "משום", "אותו", "ואת", "בנו"]) ∧
    (lashes a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 61).take 6 = ["אינו", "חושש", "שמא", "בנה", "של", "אחרת"]) ∧
    (worries «rabban-shimon-b-gamliel-(ii)» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.NursingAnothersYoungAndLashes
