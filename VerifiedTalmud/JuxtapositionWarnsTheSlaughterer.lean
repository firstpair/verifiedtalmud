import VerifiedTalmud.Catalog
/-! 3b:13–14. “There you shall offer and there you shall do” juxtaposes slaughter to offering up: as offering up is punished only after a warning, so is slaughter, and the juxtaposition supplies it. The flags mark a warning in place and a juxtaposition. Perhaps the question is two death penalties with one prohibition, like the necromancer and the yidoni. -/
namespace Talmud.JuxtapositionWarnsTheSlaughterer
open Catalog

def paragraph13 : List String := ["למאן", "דמייתי", "לה", "בהיקש", "אמר", "קרא", "(דברים", "יב,", "יד)", "שם", "תעלה", "ושם", "תעשה", "מקיש", "שחיטה", "להעלאה", "מה", "העלאה", "לא", "ענש", "אא\"כ", "הזהיר", "אף", "שחיטה", "לא", "ענש", "אא\"כ", "הזהיר"]
def paragraph14 : List String := ["דלמא", "ב'", "מיתות", "ולאו", "אחד", "קאמרת", "מה", "היא", "אוב", "וידעוני"]

def words : List String := paragraph13 ++ paragraph14
abbrev punishedFor (warnedHere juxtaposed : Bool) : Bool := warnedHere || juxtaposed
abbrev moreDeaths (deaths lavs : Nat) : Bool := decide (lavs < deaths)

theorem textualCase  :
    ((words.drop 13).take 3 = ["מקיש", "שחיטה", "להעלאה"]) ∧
    (punishedFor false true = true ∧ punishedFor false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 6 = ["דלמא", "ב'", "מיתות", "ולאו", "אחד", "קאמרת"]) ∧
    (moreDeaths 2 1 = true ∧ moreDeaths 1 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JuxtapositionWarnsTheSlaughterer
