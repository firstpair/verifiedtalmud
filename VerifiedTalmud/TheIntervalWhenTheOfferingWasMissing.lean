import VerifiedTalmud.Catalog
/-! 112a:6. Use a half-open interval from loss to recovery. If the replacement is designated at loss and recovery comes later, the timing condition holds. The other conditions of Rabbi’s ruling are fixed. A replacement designated after recovery falls outside this particular condition. This leaves any other grounds undecided. -/
namespace Talmud.TheIntervalWhenTheOfferingWasMissing
open Catalog

def words : List String := ["למה", "הדבר", "דומה", "למה", "לי", "הא", "מני", "רבי", "היא", "דאמר", "אבודה", "בשעת", "הפרשה", "מתה"]

abbrev missingAt (lost recovered designated : Nat) := lost ≤ designated ∧ designated < recovered

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 1 = ["רבי"]) else
  false

theorem textualCase (l r : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 5).take 9 = ["הא", "מני", "רבי", "היא", "דאמר", "אבודה", "בשעת", "הפרשה", "מתה"]) ∧
    (l < r → missingAt l r l) := by
  refine ⟨by decide, ?_⟩
  unfold missingAt; omega

theorem consequence (l r d : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 10).take 3 = ["אבודה", "בשעת", "הפרשה"]) ∧
    (r ≤ d → ¬ missingAt l r d) := by
  refine ⟨by decide, ?_⟩
  unfold missingAt; omega

end Talmud.TheIntervalWhenTheOfferingWasMissing
