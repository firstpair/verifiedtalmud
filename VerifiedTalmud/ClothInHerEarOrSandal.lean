import VerifiedTalmud.Catalog
/-! 65a:2–3. The first flag says the cloth is tied to her ear, the second that a sandal cloth is tied to the sandal, the third that the cloth is in her ear. An ear cloth is allowed only if tied to her ear. With the same flags, a sandal cloth is allowed only if tied to the sandal, so that she will not carry it. -/
namespace Talmud.ClothInHerEarOrSandal
open Catalog

def paragraph2 : List String := ["ובמוך", "שבאזנה:", "תני", "רמי", "בר", "יחזקאל", "והוא", "שקשור", "באזנה:"]
def paragraph3 : List String := ["ובמוך", "שבסנדלה:", "תני", "רמי", "בר", "יחזקאל", "והוא", "שקשור", "לה", "בסנדלה:"]

def words : List String := paragraph2 ++ paragraph3
abbrev padAllowed (tiedToEar tiedToSandal inEar : Bool) := if inEar then tiedToEar else tiedToSandal

def inPassage (p : Person) : Bool :=
  if p = «rami-b-yechezkel» then decide ((words.drop 2).take 4 = ["תני", "רמי", "בר", "יחזקאל"]) else
  false

theorem textualCase (e s : Bool) :
    (inPassage «rami-b-yechezkel» = true ∧
     (words.drop 6).take 3 = ["והוא", "שקשור", "באזנה:"]) ∧
    (padAllowed e s true = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

theorem consequence (e s : Bool) :
    (inPassage «rami-b-yechezkel» = true ∧
     (words.drop 15).take 3 = ["והוא", "שקשור", "לה"]) ∧
    (padAllowed e s false = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.ClothInHerEarOrSandal
