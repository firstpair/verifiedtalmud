import VerifiedTalmud.Catalog
/-! 4:3:3. Forbidden. A question. -/
namespace Talmud.StoveAndInsulation
open Catalog

def words : List String := ["מִכִּירָה", "לִטְמִינָה", "אָסוּר.", "מִטְּמִינָה", "לְכִירָה", "אָסוּר.", "מִטְּמִינָה", "לִטְמִינָה", "צְרִיכָה."]

abbrev forbidden3911 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מִכִּירָה", "לִטְמִינָה", "אָסוּר."]) ∧
    (forbidden3911 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["מִטְּמִינָה", "לִטְמִינָה", "צְרִיכָה."]) ∧
    (forbidden3911 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StoveAndInsulation
