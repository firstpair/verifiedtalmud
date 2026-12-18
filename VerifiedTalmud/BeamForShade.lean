import VerifiedTalmud.Catalog
/-! 6b:2. Count days; the flag says whether it is a mitzva sukka. After seven days. -/
namespace Talmud.BeamForShade
open Catalog

def words : List String := ["אמר", "רבינא", "האי", "כשורא", "דמטללתא", "עד", "תלתין", "יומין", "לא", "הוי", "חזקה", "בתר", "תלתין", "יומין", "הוי", "חזקה", "ואי", "סוכה", "דמצוה", "היא", "עד", "שבעה", "יומין", "לא", "הוי", "חזקה", "בתר", "שבעה", "יומין", "הוי", "חזקה", "ואי", "חבריה", "בטינא", "לאלתר", "הוי", "חזקה"]

abbrev privilege2872 (days : Nat) (sukka : Bool) : Bool := if sukka then days > 7 else days > 30

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 2 = ["אמר", "רבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 9 = ["האי", "כשורא", "דמטללתא", "עד", "תלתין", "יומין", "לא", "הוי", "חזקה"]) ∧
    (privilege2872 30 false = false ∧ privilege2872 31 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 16).take 10 = ["ואי", "סוכה", "דמצוה", "היא", "עד", "שבעה", "יומין", "לא", "הוי", "חזקה"]) ∧
    (privilege2872 8 true = true ∧ privilege2872 7 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BeamForShade
