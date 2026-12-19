import VerifiedTalmud.Catalog
/-! 36b:5. The flag says whether seven nations; Torah law. Not Torah. -/
namespace Talmud.TheirDaughtersTorahLaw
open Catalog

def words : List String := ["בנותיהן", "דאורייתא", "היא", "דכתיב", "(דברים", "ז,", "ג)", "לא", "תתחתן", "בם", "דאורייתא", "ז'", "אומות", "אבל", "שאר", "עובדי", "כוכבים", "לא", "ואתו", "אינהו", "וגזור", "אפילו", "דשאר", "עובדי", "כוכבים"]

abbrev torah4654 (sevenNations : Bool) : Bool := sevenNations

theorem textualCase  :
    ((words.drop 7).take 6 = ["לא", "תתחתן", "בם", "דאורייתא", "ז'", "אומות"]) ∧
    (torah4654 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["אבל", "שאר", "עובדי", "כוכבים", "לא"]) ∧
    (torah4654 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheirDaughtersTorahLaw
