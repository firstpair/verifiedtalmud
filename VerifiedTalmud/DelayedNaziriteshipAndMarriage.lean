import VerifiedTalmud.Catalog
/-! 88b:7. Count days from the declaration by a widow or divorcée. Assume uninterrupted marriage after the wedding and consider only dates strictly between declaration and onset. Exclude the two endpoints. Each of days one through twenty-nine would give authority under a test at onset but fails the Mishnah’s requirement of authority at declaration. -/
namespace Talmud.DelayedNaziriteshipAndMarriage
open Catalog

def words : List String := ["מתני׳", "(במדבר", "ל,", "י)", "ונדר", "אלמנה", "וגרושה", "יקום", "עליה", "כיצד", "אמרה", "הריני", "נזירה", "לאחר", "שלשים", "יום", "אע\"פ", "שנשאת", "בתוך", "ל'", "יום", "אינו", "יכול", "להפר"]

def intervenes (marriage : Nat) := 0 < marriage ∧ marriage < 30
def atSpeech (marriage : Nat) := marriage = 0

theorem textualCase (m : Nat) :
    ((words.drop 4).take 5 = ["ונדר", "אלמנה", "וגרושה", "יקום", "עליה"] ∧
     (words.drop 11).take 5 = ["הריני", "נזירה", "לאחר", "שלשים", "יום"]) ∧
    (intervenes m → ¬ atSpeech m ∧ m < 30) := by
  refine ⟨by decide, ?_⟩
  unfold intervenes atSpeech; omega

theorem consequence (m : Nat) :
    ((words.drop 16).take 8 = ["אע\"פ", "שנשאת", "בתוך", "ל'", "יום", "אינו", "יכול", "להפר"]) ∧
    (intervenes m ↔ 1 ≤ m ∧ m ≤ 29) := by
  refine ⟨by decide, ?_⟩
  unfold intervenes; omega

end Talmud.DelayedNaziriteshipAndMarriage
