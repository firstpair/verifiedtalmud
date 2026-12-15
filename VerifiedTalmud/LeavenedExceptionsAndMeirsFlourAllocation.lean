import VerifiedTalmud.Catalog
/-! 52b:12–13. ThanksgivingLeaven denotes only the leavened component of the thanksgiving offering. Under Meir’s method draw a portion from the existing flour. Track original flour units independently of changes in dough volume. -/
namespace Talmud.LeavenedExceptionsAndMeirsFlourAllocation
open Catalog

def paragraph12 : List String := ["מתני׳", "כל", "המנחות", "באות", "מצה", "חוץ", "מחמץ", "שבתודה", "ושתי", "הלחם", "שהן", "באות", "חמץ"]
def paragraph13 : List String := ["ר\"מ", "אומר", "השאור", "בודה", "להן", "מתוכן", "ומחמצן"]

def words : List String := paragraph12 ++ paragraph13
abbrev teacher := «rabbi-meir»
inductive Portion where | ordinary | thanksgivingLeaven | twoLoaves deriving DecidableEq
abbrev leavened (p : Portion) := p != .ordinary
abbrev recombined (total starter : Nat) := total - starter + starter

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 13).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (p : Portion) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 12 = ["כל", "המנחות", "באות", "מצה", "חוץ", "מחמץ", "שבתודה", "ושתי", "הלחם", "שהן", "באות", "חמץ"]) ∧
    (leavened p = true ↔ p = .thanksgivingLeaven ∨ p = .twoLoaves) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s n : Nat) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 13).take 7 = ["ר\"מ", "אומר", "השאור", "בודה", "להן", "מתוכן", "ומחמצן"]) ∧
    (s ≤ n → teacher = «rabbi-meir» ∧ recombined n s = n) := by
  refine ⟨by decide, ?_⟩
  intro h; constructor; rfl; unfold recombined; omega

end Talmud.LeavenedExceptionsAndMeirsFlourAllocation
