import VerifiedTalmud.Catalog
/-! 38b:12. The first flag says he transgressed a covenant, the second that the covenant is God’s. Rav Naḥman calls Adam a denier of the fundamental principle, linking “transgressed the covenant” with “forsook the covenant of the Lord”. Plain רב נחמן is taken as rav-nachman-b-yaakov. “Covenant” in Hosea is read with “they forsook the covenant of the Lord”: transgressing God’s covenant is denial. -/
namespace Talmud.AdamDeniedTheFundamental
open Catalog

def words : List String := ["רב", "נחמן", "אמר", "כופר", "בעיקר", "היה", "כתיב", "הכא", "עברו", "ברית", "וכתיב", "התם", "(את", "בריתי", "הפר)", "(ירמיהו", "כב,", "ט)", "ואמרו", "על", "אשר", "עזבו", "(את)", "ברית", "ה'", "(אלהי", "אבותם)"]

abbrev denier (transgressed godsCovenant : Bool) : Bool := transgressed && godsCovenant

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["רב", "נחמן"]) else
  false

theorem textualCase (t g : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 3 = ["כופר", "בעיקר", "היה"]) ∧
    (denier t g = true ↔ t = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases g <;> decide

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 6).take 4 = ["כתיב", "הכא", "עברו", "ברית"]) ∧
    (denier true true = true ∧ denier true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AdamDeniedTheFundamental
