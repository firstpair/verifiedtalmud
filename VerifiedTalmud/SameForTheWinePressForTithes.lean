import VerifiedTalmud.Catalog
/-! 10:6:5. A wine press is treated the same way. The speaker, a plain Rebbi Ḥiyya, is left unnamed: the plain name is ambiguous in the Jerusalem Talmud. The flags mark a wine press and the matter of tithes. The extension is stated for tithes only. -/
namespace Talmud.SameForTheWinePressForTithes
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "חִיָיה.", "וְכֵן", "בְּגַת", "לְעִנְיָין", "מַעֲשֵׂר."]

abbrev applies (winePress forTithes : Bool) : Bool := winePress && forTithes

theorem textualCase  :
    ((words.drop 3).take 2 = ["וְכֵן", "בְּגַת"]) ∧
    (applies true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    ((words.drop 5).take 2 = ["לְעִנְיָין", "מַעֲשֵׂר."]) ∧
    (applies w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.SameForTheWinePressForTithes
