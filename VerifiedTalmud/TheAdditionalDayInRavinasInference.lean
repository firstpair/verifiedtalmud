import VerifiedTalmud.Catalog
/-! 37a:1–2. Model the age boundary in Ravina’s reported ritual impurity reasoning. Use completed years and a day offset within the current year. The passage gives no numbered identification of Ravina. The proposed additional distinction is rejected. Isolate the calendar test in this specific inference, without extending it to other categories. -/
namespace Talmud.TheAdditionalDayInRavinasInference
open Catalog

def paragraph1 : List String := ["הואיל", "וראוי", "לביאה", "מטמא", "נמי", "בזיבה", "אמר", "רבינא", "הלכך", "הא", "תינוקת", "עובדת", "כוכבים", "בת", "ג'", "שנים", "ויום", "אחד", "הואיל", "וראויה", "לביאה", "מטמאה", "נמי", "בזיבה"]
def paragraph2 : List String := ["פשיטא", "מהו", "דתימא", "האי", "ידע", "לארגולי", "והא", "לא", "ידעה", "לארגולי", "קמ\"ל"]

def words : List String := paragraph1 ++ paragraph2
abbrev reaches72 (completedYears extraDays : Nat) := 3 < completedYears ∨ (completedYears = 3 ∧ 1 ≤ extraDays)

theorem textualCase (d : Nat) :
    ((words.drop 6).take 12 = ["אמר", "רבינא", "הלכך", "הא", "תינוקת", "עובדת", "כוכבים", "בת", "ג'", "שנים", "ויום", "אחד"] ∧
     (words.drop 21).take 3 = ["מטמאה", "נמי", "בזיבה"]) ∧
    (reaches72 3 d ↔ 0 < d) := by
  refine ⟨by decide, ?_⟩
  unfold reaches72
  omega

theorem consequence (y : Nat) :
    ((words.drop 25).take 10 = ["מהו", "דתימא", "האי", "ידע", "לארגולי", "והא", "לא", "ידעה", "לארגולי", "קמ\"ל"]) ∧
    ((¬ reaches72 y 0 ∧ reaches72 y 1) ↔ y = 3) := by
  refine ⟨by decide, ?_⟩
  unfold reaches72
  omega

end Talmud.TheAdditionalDayInRavinasInference
