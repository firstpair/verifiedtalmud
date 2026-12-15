import VerifiedTalmud.Catalog
/-! 6b:9–11. Fix an incident between sacrifices. The second flag describes the position in the sequential alternative only. Allow the incident to precede the second designation without assuming the verse requires this sequence. -/
namespace Talmud.TheSecondGoatAndInterveningImpurity
open Catalog

def paragraph9 : List String := ["והא", "הכא", "דעשה", "דלאחר", "הפרשה", "וקא", "מכפרא"]
def paragraph10 : List String := ["אי", "דאפרשינהו", "בבת", "אחת", "הכי", "נמי", "הכא", "במאי", "עסקינן", "דאפרשינהו", "בזה", "אחר", "זה"]
def paragraph11 : List String := ["וליקו", "ולימא", "ליה", "לקרא", "דכי", "כתיבא", "בזה", "אחר", "זה", "כתיבא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev afterSecond (together beforeSecond : Bool) := together || !beforeSecond

theorem textualCase (b : Bool) :
    ((words.drop 0).take 7 = ["והא", "הכא", "דעשה", "דלאחר", "הפרשה", "וקא", "מכפרא"] ∧
     (words.drop 7).take 6 = ["אי", "דאפרשינהו", "בבת", "אחת", "הכי", "נמי"]) ∧
    (afterSecond true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    ((words.drop 16).take 4 = ["דאפרשינהו", "בזה", "אחר", "זה"] ∧
     (words.drop 20).take 10 = ["וליקו", "ולימא", "ליה", "לקרא", "דכי", "כתיבא", "בזה", "אחר", "זה", "כתיבא"]) ∧
    (afterSecond false b ≠ afterSecond true b ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheSecondGoatAndInterveningImpurity
