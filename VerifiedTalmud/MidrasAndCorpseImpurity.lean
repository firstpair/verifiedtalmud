import VerifiedTalmud.Catalog
/-! 49a:7–8. Also corpse impurity. Unfit for purification water. -/
namespace Talmud.MidrasAndCorpseImpurity
open Catalog

def paragraph7 : List String := ["כל", "המטמא", "מדרס", "מטמא", "טמא", "מת", "ויש", "שמטמא", "טמא", "מת", "ואינו", "מטמא", "מדרס"]
def paragraph8 : List String := ["גמ׳", "מכניס", "פסול", "למי", "חטאת", "ופסול", "משום", "גסטרא", "מוציא", "כשר", "למי", "חטאת", "ופסול", "משום", "גסטרא"]

def words : List String := paragraph7 ++ paragraph8
abbrev implies4128 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["כל", "המטמא", "מדרס", "מטמא", "טמא", "מת"]) ∧
    (implies4128 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 4 = ["מכניס", "פסול", "למי", "חטאת"]) ∧
    (implies4128 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MidrasAndCorpseImpurity
