import VerifiedTalmud.Catalog
/-! 4a:17. The first tanna still requires written support. Rabban Shimon ben Gamliel treats adoption as sufficient in this case. Fix adoption throughout and vary whether there is explicit written support. -/
namespace Talmud.AdoptedPracticeWithoutAnExplicitText
open Catalog

def words : List String := ["אלא", "איכא", "בינייהו", "דלא", "כתיבא", "ואחזיקו", "בה", "תנא", "קמא", "סבר", "כיון", "דלא", "כתיבא", "אע\"ג", "דאחזיקו", "בה", "נמי", "לא", "רשב\"ג", "סבר", "כיון", "דאחזוק", "אחזוק"]

abbrev relies112 (gamliel explicit adopted : Bool) := adopted && (gamliel || explicit)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 18).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 4 = ["דלא", "כתיבא", "ואחזיקו", "בה"] ∧
     (words.drop 7).take 11 = ["תנא", "קמא", "סבר", "כיון", "דלא", "כתיבא", "אע\"ג", "דאחזיקו", "בה", "נמי", "לא"] ∧
     (words.drop 18).take 5 = ["רשב\"ג", "סבר", "כיון", "דאחזוק", "אחזוק"]) ∧
    (relies112 g false true = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 1).take 6 = ["איכא", "בינייהו", "דלא", "כתיבא", "ואחזיקו", "בה"] ∧
     (words.drop 20).take 3 = ["כיון", "דאחזוק", "אחזוק"]) ∧
    (relies112 true e true ≠ relies112 false e true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AdoptedPracticeWithoutAnExplicitText
