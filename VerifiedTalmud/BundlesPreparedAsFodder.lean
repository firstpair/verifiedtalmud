import VerifiedTalmud.Catalog
/-! 126b:14. Only if they were prepared as animal fodder; the flags mark preparation and that the item is such a bundle. The English beside this Hebrew paragraph belongs to the next one, after the chapter-closing line. Straw, wood and twigs: three kinds. -/
namespace Talmud.BundlesPreparedAsFodder
open Catalog

def words : List String := ["חבילי", "קש", "וחבילי", "עצים", "וחבילי", "זרדים", "אם", "התקינן", "למאכל", "בהמה", "מטלטלין", "אותן", "ואם", "לאו", "אין", "מטלטלין", "אותן"]

abbrev mayMove (prepared bundle : Bool) : Bool := prepared || !bundle
abbrev bundleKinds : Nat := 3

theorem textualCase (b : Bool) :
    ((words.drop 6).take 6 = ["אם", "התקינן", "למאכל", "בהמה", "מטלטלין", "אותן"]) ∧
    (mayMove true b = true ∧ mayMove false true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    ((words.drop 0).take 6 = ["חבילי", "קש", "וחבילי", "עצים", "וחבילי", "זרדים"]) ∧
    (bundleKinds = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BundlesPreparedAsFodder
