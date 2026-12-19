import VerifiedTalmud.Catalog
/-! 5a:8. Those at Sinai. Those standing at Mount Sinai. -/
namespace Talmud.ThoseAtSinai
open Catalog

def words : List String := ["והכתיב", "(דברים", "ה,", "כו)", "למען", "ייטב", "להם", "ולבניהם", "וגו'", "לאותן", "העומדים", "על", "הר", "סיני"]

abbrev forSinai3590 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 4 = ["למען", "ייטב", "להם", "ולבניהם"]) ∧
    (forSinai3590 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["לאותן", "העומדים", "על", "הר", "סיני"]) ∧
    (forSinai3590 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThoseAtSinai
