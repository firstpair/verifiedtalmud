import VerifiedTalmud.Catalog
/-! 20b:8. By one view. Rabbi’s. -/
namespace Talmud.AccordingToRabbiYehudaHaNasi
open Catalog

def words : List String := ["גמ׳", "כשתימצי", "לומר", "לדברי", "רבי"]

abbrev view3087 : String := "Rabbi"

theorem textualCase  :
    ((words.drop 0).take 3 = ["גמ׳", "כשתימצי", "לומר"]) ∧
    (view3087 = "Rabbi") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["לדברי", "רבי"]) ∧
    (view3087 = "Rabbi") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AccordingToRabbiYehudaHaNasi
