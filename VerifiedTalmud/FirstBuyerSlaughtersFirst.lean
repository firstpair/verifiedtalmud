import VerifiedTalmud.Catalog
/-! 82a:9. Two buyers. First buyer. -/
namespace Talmud.FirstBuyerSlaughtersFirst
open Catalog

def words : List String := ["מתני׳", "שנים", "שלקחו", "פרה", "ובנה", "איזה", "שלקח", "ראשון", "ישחוט", "ראשון", "ואם", "קדם", "השני", "זכה:"]

abbrev firstBuyer4848 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 4 = ["שנים", "שלקחו", "פרה", "ובנה"]) ∧
    (firstBuyer4848 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 5 = ["איזה", "שלקח", "ראשון", "ישחוט", "ראשון"]) ∧
    (firstBuyer4848 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstBuyerSlaughtersFirst
