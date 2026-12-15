import VerifiedTalmud.Catalog
/-! 97a:14–15. The numbers rank sanctity: 1 for the lenient meat, 2 for the stringent. When the stringent meat imparts flavor, the lenient is eaten under the stringent rules. Without imparted flavor the lenient meat keeps its own rules. -/
namespace Talmud.LenientCookedLikeStringent
open Catalog

def paragraph14 : List String := ["גמ׳", "מאי", "קאמר", "אם", "יש", "בהן", "בנותן", "טעם", "הרי", "הקלין", "נאכלין", "כחמורין", "וטעונין", "מריקה", "ושטיפה", "ופוסלין", "במגע"]
def paragraph15 : List String := ["אין", "בהן", "בנותן", "טעם", "אין", "הקלין", "נאכלין", "כחמורים", "ואין", "טעונין", "מריקה", "ושטיפה", "ואין", "פוסלין", "במגע"]

def words : List String := paragraph14 ++ paragraph15
abbrev treatedAs (flavor : Bool) (lenient stringent : Nat) : Nat := if flavor then stringent else lenient

theorem textualCase  :
    ((words.drop 3).take 9 = ["אם", "יש", "בהן", "בנותן", "טעם", "הרי", "הקלין", "נאכלין", "כחמורין"]) ∧
    (treatedAs true 1 2 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 8 = ["אין", "בהן", "בנותן", "טעם", "אין", "הקלין", "נאכלין", "כחמורים"]) ∧
    (treatedAs false 1 2 = 1 ∧ treatedAs false 1 2 < treatedAs true 1 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LenientCookedLikeStringent
