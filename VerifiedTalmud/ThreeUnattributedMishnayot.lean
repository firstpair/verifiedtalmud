import VerifiedTalmud.Catalog
/-! 101b:11–12. For refusal there are two unattributed mishnayot, for ḥalitza three, so ḥalitza seems to have more support. The count of unattributed mishnayot does not matter; what decides is an unattributed mishna placed where a dispute is recorded. The first flag marks an unattributed mishna, the second that it stands in the place of a dispute. -/
namespace Talmud.ThreeUnattributedMishnayot
open Catalog

def paragraph11 : List String := ["אלא", "התם", "תרי", "סתמי", "הכא", "תלתא", "סתמי"]
def paragraph12 : List String := ["מכדי", "הא", "סתמא", "והא", "סתמא", "מה", "לי", "חד", "סתם", "מה", "לי", "תרי", "סתם", "מה", "לי", "תלתא", "אלא", "אמר", "רב", "נחמן", "בר", "יצחק", "הואיל", "וסתם", "במקום", "מחלוקת"]

def words : List String := paragraph11 ++ paragraph12
abbrev moreStam (a b : Nat) : Bool := decide (a > b)
abbrev decisive (stam inDispute : Bool) : Bool := stam && inDispute

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 24).take 5 = ["אמר", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 1).take 6 = ["התם", "תרי", "סתמי", "הכא", "תלתא", "סתמי"]) ∧
    (moreStam 3 2 = true ∧ moreStam 2 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 29).take 4 = ["הואיל", "וסתם", "במקום", "מחלוקת"]) ∧
    (decisive true d = d ∧ decisive false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ThreeUnattributedMishnayot
