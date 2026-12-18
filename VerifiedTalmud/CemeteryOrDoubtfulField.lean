import VerifiedTalmud.Catalog
/-! 47a:23–24. The flag says whether the impurity is by Torah law. A beit haperas, impure by rabbinic law. -/
namespace Talmud.CemeteryOrDoubtfulField
open Catalog

def paragraph23 : List String := ["בית", "הקברות", "ס\"ד", "טומאה", "דאורייתא", "היא"]
def paragraph24 : List String := ["אלא", "בבית", "הפרס", "דרבנן"]

def words : List String := paragraph23 ++ paragraph24
abbrev priestMayEnter2313 (torahImpurity : Bool) := !torahImpurity

theorem textualCase  :
    ((words.drop 3).take 3 = ["טומאה", "דאורייתא", "היא"]) ∧
    (priestMayEnter2313 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 4 = ["אלא", "בבית", "הפרס", "דרבנן"]) ∧
    (priestMayEnter2313 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CemeteryOrDoubtfulField
