import VerifiedTalmud.Catalog
/-! 42a:10–12. The flags say the person is a minor and knows how to wave it. A minor who knows how is obligated, by the duty of training. Rav Hamnuna, who explains which Torah verse is taught first, has two catalog entries and is not linked. The flags say he can answer questions and the doubt arose in a private domain. Then the private domain rule applies and the doubt is impure; in a public domain it is pure. -/
namespace Talmud.MinorsTrustedByTheirSkills
open Catalog

def paragraph10 : List String := ["קטן", "היודע", "לנענע:", "ת\"ר", "קטן", "היודע", "לנענע", "חייב", "בלולב", "להתעטף", "חייב", "בציצית", "לשמור", "תפילין", "אביו", "לוקח", "לו", "תפילין", "יודע", "לדבר", "אביו", "לומדו", "תורה", "וק\"ש"]
def paragraph11 : List String := ["תורה", "מאי", "היא", "א\"ר", "המנונא", "(דברים", "לג,", "ד)", "תורה", "צוה", "לנו", "משה", "מורשה", "קהלת", "יעקב", "ק\"ש", "מאי", "היא", "פסוק", "ראשון"]
def paragraph12 : List String := ["היודע", "לשמור", "גופו", "אוכלין", "על", "גופו", "טהרות", "לשמור", "את", "ידיו", "אוכלין", "על", "ידיו", "טהרות", "היודע", "לישאל", "ברשות", "היחיד", "ספיקו", "טמא", "ברשות", "הרבים", "ספיקו", "טהור", "היודע", "לפרוס", "כפיו", "חולקין", "לו", "תרומה", "בבית", "הגרנות"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev lulavObligation (minor knowsToWave : Bool) : Bool := !minor || knowsToWave
abbrev doubtImpure (canBeAsked privateDomain : Bool) : Bool := canBeAsked && privateDomain

theorem textualCase (w : Bool) :
    ((words.drop 4).take 5 = ["קטן", "היודע", "לנענע", "חייב", "בלולב"]) ∧
    (lulavObligation true true = true ∧ lulavObligation true false = false ∧ lulavObligation false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    ((words.drop 60).take 8 = ["ברשות", "היחיד", "ספיקו", "טמא", "ברשות", "הרבים", "ספיקו", "טהור"]) ∧
    (doubtImpure true true = true ∧ doubtImpure true false = false ∧ doubtImpure false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MinorsTrustedByTheirSkills
