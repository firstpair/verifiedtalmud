import VerifiedTalmud.Catalog
/-! 27a:3–4. The flags mark identifying marks and claimants. Anything with both must be announced, like the garment. The flags mark inclusion in “every lost item of your brother” and identifying marks. It was included there; it is singled out to teach the marks rule. -/
namespace Talmud.GarmentWithMarksAndClaimants
open Catalog

def paragraph3 : List String := ["מתני׳", "אף", "השמלה", "היתה", "בכלל", "כל", "אלו", "ולמה", "יצאת", "להקיש", "אליה", "לומר", "לך", "מה", "שמלה", "מיוחדת", "שיש", "בה", "סימנין", "ויש", "לה", "תובעין", "אף", "כל", "דבר", "שיש", "בו", "סימנין", "ויש", "לו", "תובעים", "חייב", "להכריז:"]
def paragraph4 : List String := ["גמ׳", "מאי", "בכלל", "כל", "אלו", "אמר", "רבא", "בכלל", "(דברים", "כב,", "ג)", "כל", "אבדת", "אחיך"]

def words : List String := paragraph3 ++ paragraph4
abbrev mustAnnounce (marks claimants : Bool) : Bool := marks && claimants
abbrev returnable (inGeneralClause hasMarks : Bool) : Bool := inGeneralClause && hasMarks

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 38).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (m c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 7 = ["שיש", "בו", "סימנין", "ויש", "לו", "תובעים", "חייב"]) ∧
    (mustAnnounce m c = true ↔ m = true ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

theorem consequence (g m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 38).take 3 = ["אמר", "רבא", "בכלל"] ∧
     (words.drop 44).take 3 = ["כל", "אבדת", "אחיך"]) ∧
    (returnable g m = true ↔ g = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases m <;> decide

end Talmud.GarmentWithMarksAndClaimants
