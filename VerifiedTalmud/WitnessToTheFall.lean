import VerifiedTalmud.Catalog
/-! 56b:15. The injured man falls from the roof to the ground. The Roman brings the man’s son before him. The next page specifies that the apparent killing is an illusion. -/
namespace Talmud.WitnessToTheFall
open Catalog

def words : List String := ["ההוא", "ארמאה", "דחזייה", "לההוא", "גברא", "דנפל", "מאיגרא", "לארעא", "פקעיה", "כרסיה", "ונפוק", "מעייניה", "אתייה", "לבריה", "ושחטיה", "קמיה"]

abbrev fall581 := (words.drop 5).take 3
abbrev ending581 := words.reverse.take 4

theorem textualCase  :
    ((words.drop 5).take 3 = ["דנפל", "מאיגרא", "לארעא"]) ∧
    (fall581 = ["דנפל", "מאיגרא", "לארעא"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["אתייה", "לבריה", "ושחטיה", "קמיה"]) ∧
    (ending581.reverse = ["אתייה", "לבריה", "ושחטיה", "קמיה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessToTheFall
