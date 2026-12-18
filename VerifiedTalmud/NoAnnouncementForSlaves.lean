import VerifiedTalmud.Catalog
/-! 100b:10. Three kinds. They might hear and flee; movables and contracts might be stolen. -/
namespace Talmud.NoAnnouncementForSlaves
open Catalog

def words : List String := ["ואלו", "הן", "דברים", "שאין", "מכריזין", "עליהן", "העבדים", "והמטלטלין", "והשטרות", "עבדים", "טעמא", "מאי", "שמא", "ישמעו", "ויברחו", "מטלטלין", "ושטרות", "שמא", "יגנבו"]

abbrev unannounced2465 : List String := ["slaves","movables","contracts"]

theorem textualCase  :
    ((words.drop 6).take 3 = ["העבדים", "והמטלטלין", "והשטרות"]) ∧
    (unannounced2465.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 3 = ["שמא", "ישמעו", "ויברחו"]) ∧
    (unannounced2465.head? = some "slaves") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoAnnouncementForSlaves
