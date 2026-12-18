import VerifiedTalmud.Catalog
/-! 80b:5. The flag says whether he is with two women. Women are lightly persuaded. -/
namespace Talmud.SchoolOfEliyahu
open Catalog

def words : List String := ["גמ׳", "מ\"ט", "תנא", "דבי", "אליהו", "הואיל", "ונשים", "דעתן", "קלות", "עליהן"]

abbrev allowed2964 (twoWomen : Bool) : Bool := !twoWomen

theorem textualCase  :
    ((words.drop 0).take 2 = ["גמ׳", "מ\"ט"]) ∧
    (allowed2964 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 8 = ["תנא", "דבי", "אליהו", "הואיל", "ונשים", "דעתן", "קלות", "עליהן"]) ∧
    (allowed2964 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SchoolOfEliyahu
