import VerifiedTalmud.Catalog
/-! 52a:1–2. For a minor’s deposit distinguish making provision during life from the default return to heirs after death. Apply the general instruction to the minor’s case. An unpersuasive identification is disregarded in this reading. -/
namespace Talmud.TheMinorsDepositAndFinalInstructions
open Catalog

def paragraph1 : List String := ["קבל", "מן", "הקטן", "יעשה", "לו", "סגולה", "ואם", "מת", "יחזיר", "ליורשיו"]
def paragraph2 : List String := ["וכולן", "שאמרו", "בשעת", "מיתתן", "של", "פלוני", "הן", "יעשה", "כפירושן", "ואם", "לאו", "יעשה", "פירוש", "לפירושן"]

def words : List String := paragraph1 ++ paragraph2
inductive Destination74 where
  | provision | heirs | named
  deriving DecidableEq
def destination74 (died credibleDirection : Bool) : Destination74 :=
  if !died then .provision else if credibleDirection then .named else .heirs

theorem textualCase (d : Bool) :
    ((words.drop 0).take 10 = ["קבל", "מן", "הקטן", "יעשה", "לו", "סגולה", "ואם", "מת", "יחזיר", "ליורשיו"]) ∧
    ((destination74 d false = .heirs ↔ d = true) ∧ (destination74 d false = .provision ↔ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d c : Bool) :
    ((words.drop 10).take 14 = ["וכולן", "שאמרו", "בשעת", "מיתתן", "של", "פלוני", "הן", "יעשה", "כפירושן", "ואם", "לאו", "יעשה", "פירוש", "לפירושן"]) ∧
    ((destination74 d c ≠ destination74 d false) ↔ d = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.TheMinorsDepositAndFinalInstructions
