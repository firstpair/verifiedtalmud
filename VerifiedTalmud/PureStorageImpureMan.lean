import VerifiedTalmud.Catalog
/-! 35a:5. The flag says whether the man is impure. He cannot return them. -/
namespace Talmud.PureStorageImpureMan
open Catalog

def words : List String := ["מתניתין", "נמי", "במוקצה", "טהור", "וגברא", "טמא", "דלא", "מצי", "מהדר", "ליה", "והלא", "מוחזרין", "ועומדין", "הן"]

abbrev mayReturn2738 (impureMan : Bool) : Bool := !impureMan

theorem textualCase  :
    ((words.drop 0).take 6 = ["מתניתין", "נמי", "במוקצה", "טהור", "וגברא", "טמא"]) ∧
    (mayReturn2738 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["דלא", "מצי", "מהדר", "ליה"]) ∧
    (mayReturn2738 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PureStorageImpureMan
