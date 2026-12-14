import VerifiedTalmud.Catalog
/-! 88b:10–11. The first flag marks that she claims her ketuba, the second an explanation that ties her oath to that claim. It fails when she does not claim. He then explains that Rabbi Shimon excludes Rabbi Eliezer’s view; Rabbi Eliezer is abbreviated and not linked. He raises an objection, then gives his own explanation. -/
namespace Talmud.OathWhenNotClaimingKetuba
open Catalog

def paragraph10 : List String := ["מתקיף", "לה", "רב", "פפא", "התינח", "כל", "זמן", "שתובעת", "כתובתה", "אינה", "תובעת", "כתובתה", "מאי", "איכא", "למימר"]
def paragraph11 : List String := ["אלא", "אמר", "רב", "פפא", "לאפוקי", "מדר\"א", "ומחלוקתו:"]

def words : List String := paragraph10 ++ paragraph11
abbrev explained (claimsKetuba oathOnlyWhenClaiming : Bool) := !oathOnlyWhenClaiming || claimsKetuba
abbrev objections (first second : Nat) : Nat := first + second

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["מתקיף", "לה", "רב", "פפא"]) else
  false

theorem textualCase (o c : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 4).take 11 = ["התינח", "כל", "זמן", "שתובעת", "כתובתה", "אינה", "תובעת", "כתובתה", "מאי", "איכא", "למימר"]) ∧
    (explained true o = true ∧ explained false true = false ∧ explained c false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases c <;> decide

theorem consequence (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 0).take 4 = ["מתקיף", "לה", "רב", "פפא"]) ∧
    (a = 1 → b = 1 → objections a b = 2) := by
  refine ⟨by decide, ?_⟩
  unfold objections
  omega

end Talmud.OathWhenNotClaimingKetuba
