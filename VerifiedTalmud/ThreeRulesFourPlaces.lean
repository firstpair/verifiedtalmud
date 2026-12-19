import VerifiedTalmud.Catalog
/-! 14b:1–3. Three in four. Monetary valuation. -/
namespace Talmud.ThreeRulesFourPlaces
open Catalog

def paragraph1 : List String := ["שלשה", "כללות", "בארבע", "מקומות"]
def paragraph2 : List String := ["מתני׳", "שום", "כסף", "שוה", "כסף", "בפני", "ב\"ד", "ועל", "פי", "עדים", "בני", "חורין", "בני", "ברית", "והנשים", "בכלל", "הנזק", "והניזק", "והמזיק", "בתשלומין"]
def paragraph3 : List String := ["גמ׳", "מאי", "שום", "כסף"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev rules5216 : Nat := 3

theorem textualCase  :
    ((words.drop 0).take 4 = ["שלשה", "כללות", "בארבע", "מקומות"]) ∧
    (rules5216 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["שום", "כסף", "שוה", "כסף"]) ∧
    (rules5216 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeRulesFourPlaces
