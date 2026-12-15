import VerifiedTalmud.Catalog
/-! 104b:5–8. Take both assessments as supplied currency amounts. Exclude the principal already paid. The pair records the monetary amount and liability for the guilt offering. Leave the conflicting teaching unresolved. -/
namespace Talmud.TheFifthAsAnInheritedMonetaryClaim
open Catalog

def paragraph5 : List String := ["נתן", "לו", "את", "הקרן", "וכו':", "אלמא", "חומש", "ממונא", "הוא", "ואם", "מיית", "משלמי", "ליה", "יורשין"]
def paragraph6 : List String := ["ותנן", "נמי", "נתן", "את", "הקרן", "ונשבע", "על", "החומש", "הרי", "מוסיף", "חומש", "על", "חומש", "אלמא", "חומשא", "ממונא", "הוא"]
def paragraph7 : List String := ["ותניא", "נמי", "הכי", "הגוזל", "את", "חבירו", "ונשבע", "לו", "ומת", "יורשין", "משלמים", "קרן", "וחומש", "ופטורין", "מן", "האשם"]
def paragraph8 : List String := ["ויורשין", "בני", "שלומי", "חומשא", "דאבוהון", "הוו", "(אלמא", "חומש", "ממונא", "הוא", "ובעי", "שלומי", "יורשין)", "ורמינהו", "עדיין", "אני", "אומר", "אימתי", "אינו", "משלם", "חומש", "על", "גזל", "אביו", "בזמן", "שלא", "נשבע", "לא", "הוא", "ולא", "אביו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8
abbrev financial (principal fifth : Nat) := principal + fifth
abbrev inherited (principal fifth : Nat) := (financial principal fifth,false)

theorem textualCase (a b : Nat) :
    ((words.drop 16).take 11 = ["נתן", "את", "הקרן", "ונשבע", "על", "החומש", "הרי", "מוסיף", "חומש", "על", "חומש"] ∧
     (words.drop 27).take 4 = ["אלמא", "חומשא", "ממונא", "הוא"]) ∧
    (financial a b - a = b) := by
  refine ⟨by decide, ?_⟩
  unfold financial
  omega

theorem consequence (p f : Nat) :
    ((words.drop 40).take 7 = ["יורשין", "משלמים", "קרן", "וחומש", "ופטורין", "מן", "האשם"] ∧
     (words.drop 47).take 6 = ["ויורשין", "בני", "שלומי", "חומשא", "דאבוהון", "הוו"]) ∧
    ((inherited p f).1 - p = f ∧ (inherited p f).2 = false) := by
  refine ⟨by decide, ?_⟩
  simp [financial]

end Talmud.TheFifthAsAnInheritedMonetaryClaim
