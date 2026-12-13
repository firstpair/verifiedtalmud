import VerifiedTalmud.Catalog
/-! 70a:5. The purpose of specifying kindling separately. -/
namespace Talmud.KindlingAttribution
open Catalog

def words : List String := ["שמואל", "סבר", "לה", "כרבי", "יוסי", "דאמר", "הבערה", "ללאו", "יצאת", "דתניא", "הבערה", "ללאו", "יצאת", "דברי", "רבי", "יוסי", "ר'", "נתן", "אומר", "לחלק", "יצאת"]

def basis (p : Person) := if p = «shmuel-(amora)» then words[7]? else if p = «rabbi-yose-b-chalafta» then words[11]? else if p = «rabbi-natan-habavli» then words[19]? else none
theorem repeated : (words.drop 6).take 3 = (words.drop 10).take 3 ∧
    basis «shmuel-(amora)» = basis «rabbi-yose-b-chalafta» ∧ basis «shmuel-(amora)» ≠ basis «rabbi-natan-habavli» := by decide
theorem split (p : Person) : basis p = some "לחלק" ↔ p = «rabbi-natan-habavli» := by
  by_cases a : p = «shmuel-(amora)»
  · subst p; decide
  by_cases b : p = «rabbi-yose-b-chalafta»
  · subst p; decide
  by_cases c : p = «rabbi-natan-habavli»
  · subst p; decide
  simp [basis,a,b,c]

end Talmud.KindlingAttribution
