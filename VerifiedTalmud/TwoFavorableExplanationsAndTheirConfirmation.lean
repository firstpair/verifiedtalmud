import VerifiedTalmud.Catalog
/-! 127b:12–13. Classify the two explanations proposed by the students. The Hebrew here uses a title for the teacher. Take the concluding affirmation to cover the students’ favorable explanations. The second explanation concerns a splash on clothing. -/
namespace Talmud.TwoFavorableExplanationsAndTheirConfirmation
open Catalog

def paragraph12 : List String := ["בשעה", "שנעלתי", "במה", "חשדתוני", "אמרנו", "שמא", "דבר", "מלכות", "יש", "בינו", "לבינה"]
def paragraph13 : List String := ["בשעה", "שירדתי", "וטבלתי", "במה", "חשדתוני", "אמרנו", "שמא", "ניתזה", "צינורא", "מפיה", "על", "בגדיו", "של", "רבי", "אמר", "להם", "העבודה", "כך", "היה", "ואתם", "כשם", "שדנתוני", "לזכות", "המקום", "ידין", "אתכם", "לזכות:"]

def words : List String := paragraph12 ++ paragraph13
inductive Event where | locked | immersed deriving DecidableEq
abbrev proposed : Event → String | .locked => "דבר מלכות" | .immersed => "צינורא"
abbrev confirmed (e : Event) := proposed e ∈ ["דבר מלכות", "צינורא"]

theorem textualCase (e : Event) :
    ((words.drop 0).take 4 = ["בשעה", "שנעלתי", "במה", "חשדתוני"] ∧
     (words.drop 5).take 6 = ["שמא", "דבר", "מלכות", "יש", "בינו", "לבינה"]) ∧
    (proposed e = "דבר מלכות" ↔ e = .locked) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 11).take 3 = ["בשעה", "שירדתי", "וטבלתי"] ∧
     (words.drop 17).take 3 = ["שמא", "ניתזה", "צינורא"] ∧
     (words.drop 27).take 3 = ["העבודה", "כך", "היה"]) ∧
    (confirmed .locked ∧ confirmed .immersed ∧ proposed .locked ≠ proposed .immersed) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoFavorableExplanationsAndTheirConfirmation
