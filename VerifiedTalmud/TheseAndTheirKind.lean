import VerifiedTalmud.Catalog
/-! 23b:6–7. The flags say whether the oath names these liquids and their kind. “These and their kind”. -/
namespace Talmud.TheseAndTheirKind
open Catalog

def paragraph6 : List String := ["אלא", "כגון", "דאמר", "שבועה", "שלא", "אשתה", "ממין", "אלו", "ודלמא", "מין", "אלו", "הוא", "דלא", "שתינא", "הא", "אינהו", "גופייהו", "שתינא"]
def paragraph7 : List String := ["אימא", "שלא", "אשתה", "אלו", "ומינייהו"]

def words : List String := paragraph6 ++ paragraph7
abbrev covers2333 (these kind : Bool) := these || kind

theorem textualCase  :
    ((words.drop 14).take 4 = ["הא", "אינהו", "גופייהו", "שתינא"]) ∧
    (covers2333 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t k : Bool) :
    ((words.drop 18).take 5 = ["אימא", "שלא", "אשתה", "אלו", "ומינייהו"]) ∧
    (covers2333 t k = (t || k)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

end Talmud.TheseAndTheirKind
