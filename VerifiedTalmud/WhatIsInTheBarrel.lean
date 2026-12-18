import VerifiedTalmud.Catalog
/-! 97b:10. The flag says whether it refers to the contents. What is in the barrel. -/
namespace Talmud.WhatIsInTheBarrel
open Catalog

def words : List String := ["ומאי", "לא", "תהלך", "זו", "לא", "יהלך", "מה", "שבזו", "יותר", "מרגלי", "הבעלים"]

abbrev limited2896 (contents : Bool) : Bool := contents

theorem textualCase  :
    ((words.drop 0).take 3 = ["ומאי", "לא", "תהלך"]) ∧
    (limited2896 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 8 = ["זו", "לא", "יהלך", "מה", "שבזו", "יותר", "מרגלי", "הבעלים"]) ∧
    (limited2896 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhatIsInTheBarrel
