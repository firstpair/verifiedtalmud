import VerifiedTalmud.Catalog
/-! 15a:3. The flag says whether it is spiked. Because of an incident. -/
namespace Talmud.SpikedSandalIncident
open Catalog

def words : List String := ["אבל", "לא", "סנדל", "המסומר:", "סנדל", "המסומר", "מ\"ט", "לא", "משום", "מעשה", "שהיה"]

abbrev mayWear3279 (spiked : Bool) : Bool := !spiked

theorem textualCase  :
    ((words.drop 0).take 4 = ["אבל", "לא", "סנדל", "המסומר:"]) ∧
    (mayWear3279 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 3 = ["משום", "מעשה", "שהיה"]) ∧
    (mayWear3279 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpikedSandalIncident
