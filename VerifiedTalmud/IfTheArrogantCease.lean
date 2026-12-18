import VerifiedTalmud.Catalog
/-! 139a:7–8. The flag says whether the cause has ceased; then the fire priests cease. Then the officers cease (Zephaniah 3:15). -/
namespace Talmud.IfTheArrogantCease
open Catalog

def paragraph7 : List String := ["אי", "בטלי", "יהירי", "בטלי", "אמגושי", "דכתיב", "ואצרוף", "כבור", "סגיך"]
def paragraph8 : List String := ["אי", "בטלי", "דייני", "בטלי", "גזירפטי", "דכתיב", "(צפניה", "ג,", "טו)", "הסיר", "ה'", "משפטיך", "פנה", "אויבך"]

def words : List String := paragraph7 ++ paragraph8
abbrev ceases2447 (cause : Bool) : Bool := cause

theorem textualCase  :
    ((words.drop 0).take 5 = ["אי", "בטלי", "יהירי", "בטלי", "אמגושי"]) ∧
    (ceases2447 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 5 = ["אי", "בטלי", "דייני", "בטלי", "גזירפטי"]) ∧
    (ceases2447 true = true ∧ ceases2447 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IfTheArrogantCease
