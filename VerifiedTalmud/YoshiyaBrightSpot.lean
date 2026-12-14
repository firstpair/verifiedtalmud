import VerifiedTalmud.Catalog
/-! 133a:2. A true flag marks a leprous spot on the foreskin. A true flag marks an intention to remove the spot. The question asks why a verse is needed if the removal is unintended. -/
namespace Talmud.YoshiyaBrightSpot
open Catalog

def words : List String := ["אמר", "מר", "בשר", "אע\"פ", "שיש", "שם", "בהרת", "ימול", "דברי", "רבי", "יאשיה", "הא", "למה", "לי", "קרא", "דבר", "שאין", "מתכוין", "הוא", "ודבר", "שאין", "מתכוין", "מותר"]

abbrev circumcise (_spot : Bool) := true
abbrev allowed (intended : Bool) := !intended

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yoshiah» then decide ((words.drop 10).take 1 = ["יאשיה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 4).take 7 = ["שיש", "שם", "בהרת", "ימול", "דברי", "רבי", "יאשיה"]) ∧
    (circumcise s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yoshiah» = true ∧
     (words.drop 15).take 8 = ["דבר", "שאין", "מתכוין", "הוא", "ודבר", "שאין", "מתכוין", "מותר"]) ∧
    (allowed i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.YoshiyaBrightSpot
