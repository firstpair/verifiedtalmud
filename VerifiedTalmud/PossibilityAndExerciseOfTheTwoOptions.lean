import VerifiedTalmud.Catalog
/-! 12a:1–2. Test only the two capacity requirements. Exercise entails capacity but is optional. A positive deduction leaving a positive balance requires at least two whole perutot. This is a necessary condition alone. -/
namespace Talmud.PossibilityAndExerciseOfTheTwoOptions
open Catalog

def paragraph1 : List String := ["לא", "ס\"ד", "דומיא", "דייעוד", "מה", "ייעוד", "אע\"ג", "דאי", "בעי", "מייעד", "ואי", "בעי", "לא", "מייעד", "כל", "היכא", "דלא", "מצי", "מייעד", "לא", "הוו", "זבינא", "זביני", "ה\"נ", "כל", "היכא", "דלא", "מצי", "מיגרעא", "לא", "הוו", "זבינא", "זביני"]
def paragraph2 : List String := ["וקידושי", "אשה", "לב\"ש", "נפקא", "להו", "מאמה", "העבריה", "מה", "אמה", "העבריה", "בפרוטה", "לא", "מקניא", "אף", "אשה", "בפרוטה", "לא", "מיקדשא"]

def words : List String := paragraph1 ++ paragraph2
abbrev admissible59 (canDesignate canDeduct exercises : Bool) := canDesignate && canDeduct && (!exercises || canDesignate)
abbrev deduction59 (price : Nat) := ∃ d : Nat, 0 < d ∧ d < price

theorem textualCase (c d e : Bool) :
    ((words.drop 7).take 7 = ["דאי", "בעי", "מייעד", "ואי", "בעי", "לא", "מייעד"] ∧
     (words.drop 24).take 9 = ["כל", "היכא", "דלא", "מצי", "מיגרעא", "לא", "הוו", "זבינא", "זביני"]) ∧
    (admissible59 c d e = true ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> cases e <;> decide

theorem consequence (n : Nat) :
    ((words.drop 40).take 11 = ["מה", "אמה", "העבריה", "בפרוטה", "לא", "מקניא", "אף", "אשה", "בפרוטה", "לא", "מיקדשא"]) ∧
    (deduction59 n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨d, hd, hn⟩
    omega
  · intro h
    exact ⟨1, by decide, by omega⟩

end Talmud.PossibilityAndExerciseOfTheTwoOptions
