import VerifiedTalmud.Catalog
/-! 80b:4–8. Restrict the model to ordinary blood impurity. Bodily impurity and the exceptional unknown source in the mishna are separate cases. Fix the circumstances of impurity and vary only whether sprinkling the impure blood was deliberate. -/
namespace Talmud.IntentAtTwoStagesOfTheOffering
open Catalog

def paragraph4 : List String := ["מתני׳", "הפסח", "שנזרק", "דמו", "ואח\"כ", "נודע", "שהוא", "טמא", "הציץ", "מרצה", "נטמא", "הגוף", "אין", "הציץ", "מרצה", "מפני", "שאמרו", "הנזיר", "ועושה", "פסח", "הציץ", "מרצה", "על", "טומאת", "הדם", "ואין", "הציץ", "מרצה", "על", "טומאת", "הגוף"]
def paragraph5 : List String := ["נטמא", "טומאת", "התהום", "הציץ", "מרצה:"]
def paragraph6 : List String := ["גמ׳", "טעמא", "דנזרק", "ואח\"כ", "נודע", "אבל", "נודע", "ואח\"כ", "נזרק", "לא", "מרצה"]
def paragraph7 : List String := ["ורמינהו", "על", "מה", "הציץ", "מרצה", "על", "הדם", "ועל", "הבשר", "ועל", "החלב", "שנטמא", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון", "בין", "ביחיד", "בין", "בציבור"]
def paragraph8 : List String := ["אמר", "רבינא", "טומאתו", "בין", "בשוגג", "בין", "במזיד", "הורצה", "זריקתו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev accepted (_deliberateImpurity deliberateSprinkling : Bool) := !deliberateSprinkling

theorem textualCase (s : Bool) :
    ((words.drop 20).take 11 = ["הציץ", "מרצה", "על", "טומאת", "הדם", "ואין", "הציץ", "מרצה", "על", "טומאת", "הגוף"] ∧
     (words.drop 58).take 5 = ["שנטמא", "בין", "בשוגג", "בין", "במזיד"] ∧
     (words.drop 73).take 6 = ["טומאתו", "בין", "בשוגג", "בין", "במזיד", "הורצה"]) ∧
    (accepted true s = accepted false s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    ((words.drop 79).take 6 = ["זריקתו", "בשוגג", "הורצה", "במזיד", "לא", "הורצה"]) ∧
    (accepted i false = true ∧ accepted i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.IntentAtTwoStagesOfTheOffering
