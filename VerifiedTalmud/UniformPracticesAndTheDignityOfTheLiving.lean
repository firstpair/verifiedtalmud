import VerifiedTalmud.Catalog
/-! 27b:1–3. For each reform separately, special means membership in the group originally associated with the practice. Evaluate the two reforms independently within their respective populations. -/
namespace Talmud.UniformPracticesAndTheDignityOfTheLiving
open Catalog

def paragraph1 : List String := ["בכליכה", "והיו", "עניים", "מתביישין", "התקינו", "שיהו", "הכל", "מוציאין", "בכליכה", "מפני", "כבודן", "של", "עניים"]
def paragraph2 : List String := ["בראשונה", "היו", "מניחין", "את", "המוגמר", "תחת", "חולי", "מעים", "מתים", "והיו", "חולי", "מעים", "חיים", "מתביישין", "התקינו", "שיהו", "מניחין", "תחת", "הכל", "מפני", "כבודן", "של", "חולי", "מעים", "חיים"]
def paragraph3 : List String := ["בראשונה", "היו", "מטבילין", "את", "הכלים", "על", "גבי", "נדות", "מתות", "והיו", "נדות", "חיות", "מתביישות", "התקינו", "שיהו", "מטבילין", "על", "גבי", "כל", "הנשים", "מפני", "כבודן", "של", "נדות", "חיות", "בראשונה", "מטבילין", "על", "גבי", "זבין", "מתים", "והיו", "זבין", "חיים", "מתביישין", "התקינו", "שיהו", "מטבילין", "על", "גב", "הכל", "מפני", "כבודן", "של", "זבין", "חיים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev visible (reform special : Bool) := reform || special
abbrev distinguishable (reform : Bool) := visible reform true != visible reform false

theorem textualCase (r : Bool) :
    ((words.drop 4).take 5 = ["התקינו", "שיהו", "הכל", "מוציאין", "בכליכה"] ∧
     (words.drop 27).take 5 = ["התקינו", "שיהו", "מניחין", "תחת", "הכל"]) ∧
    (distinguishable r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 51).take 7 = ["התקינו", "שיהו", "מטבילין", "על", "גבי", "כל", "הנשים"] ∧
     (words.drop 73).take 6 = ["התקינו", "שיהו", "מטבילין", "על", "גב", "הכל"]) ∧
    ((distinguishable a || distinguishable b) = false ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.UniformPracticesAndTheDignityOfTheLiving
