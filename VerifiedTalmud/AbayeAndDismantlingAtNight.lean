import VerifiedTalmud.Catalog
/-! 95a:16–17. Assume departure otherwise begins in the morning and the food then already fails the overnight rule. Test whether departure can supply an independent ground. Allow a daytime departure with travel continuing after dark. This supplies the counterexample anticipated in the discussion. -/
namespace Talmud.AbayeAndDismantlingAtNight
open Catalog

def paragraph16 : List String := ["אמר", "אביי", "שמע", "מינה", "יש", "סילוק", "מסעות", "בלילה", "דאי", "סלקא", "דעתך", "אין", "סילוק", "מסעות", "בלילה", "אימת", "מדלי", "לצפרא", "מאי", "איריא", "משום", "יוצא", "תיפוק", "לי", "דאיפסיל", "ליה", "בלינה"]
def paragraph17 : List String := ["פשיטא", "(שמות", "יג,", "כא)", "ללכת", "יומם", "ולילה", "כתיב", "מהו", "דתימא", "הני", "מילי", "היכא", "דעקור", "ביממא", "אבל", "היכא", "דלא", "עקור", "ביממא", "בליליא", "לא", "מצו", "עקרי", "קא", "משמע", "לן"]

def words : List String := paragraph16 ++ paragraph17
abbrev distinctExit (night : Bool) := !(!night)
abbrev travelsAtNight (startedByDay startsAtNight : Bool) := startedByDay || startsAtNight

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 8 = ["אמר", "אביי", "שמע", "מינה", "יש", "סילוק", "מסעות", "בלילה"] ∧
     (words.drop 22).take 5 = ["תיפוק", "לי", "דאיפסיל", "ליה", "בלינה"]) ∧
    (distinctExit n = true ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 31).take 4 = ["ללכת", "יומם", "ולילה", "כתיב"] ∧
     (words.drop 39).take 3 = ["היכא", "דעקור", "ביממא"]) ∧
    (travelsAtNight true false = true ∧ distinctExit false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeAndDismantlingAtNight
