import VerifiedTalmud.Catalog
/-! 18b:18. His identification concerns the middle entry, a red pigment. The neighboring glosses frame it. The third entry is the resin. The list follows the local order rather than all materials mentioned in the Mishnah. -/
namespace Talmud.ThreeAramaicMaterialNames
open Catalog

def words : List String := ["היתה", "כתובה", "בסם", "כו':", "סם", "סמא", "סקרא", "אמר", "רבה", "בר", "בר", "חנה", "סקרתא", "שמה", "קומוס", "קומא"]

abbrev glossary696 := [("סם","סמא"),("סקרא","סקרתא"),("קומוס","קומא")]

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 8).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 4).take 10 = ["סם", "סמא", "סקרא", "אמר", "רבה", "בר", "בר", "חנה", "סקרתא", "שמה"]) ∧
    (glossary696[1]? = some ("סקרא","סקרתא")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     (words.drop 14).take 2 = ["קומוס", "קומא"]) ∧
    (glossary696.map Prod.snd = ["סמא","סקרתא","קומא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeAramaicMaterialNames
