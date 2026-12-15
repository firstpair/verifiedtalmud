import VerifiedTalmud.Catalog
/-! 70a:10. Use the two jar nicknames as identifiers for the two family cases. Model only her two reported responses. -/
namespace Talmud.GrandsonsAndOppositeTerumaEffects
open Catalog

def words : List String := ["כ\"ג", "פעמים", "שפוסל:", "ת\"ר", "הריני", "כפרת", "בן", "בתי", "כוזא", "שמאכילני", "בתרומה", "ואיני", "כפרת", "בן", "בתי", "כדא", "שפוסלני", "מן", "התרומה:"]

abbrev eats (smallJar : Bool) := smallJar
abbrev accepts (smallJar : Bool) := !(!smallJar)

theorem textualCase (s : Bool) :
    ((words.drop 8).take 3 = ["כוזא", "שמאכילני", "בתרומה"] ∧
     (words.drop 15).take 4 = ["כדא", "שפוסלני", "מן", "התרומה:"]) ∧
    (eats s = false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 4).take 5 = ["הריני", "כפרת", "בן", "בתי", "כוזא"] ∧
     (words.drop 11).take 5 = ["ואיני", "כפרת", "בן", "בתי", "כדא"]) ∧
    (accepts s = eats s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GrandsonsAndOppositeTerumaEffects
