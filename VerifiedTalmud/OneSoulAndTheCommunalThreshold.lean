import VerifiedTalmud.Catalog
/-! 8a:9–12. The proposal of unrestricted liability would admit cases missing a condition. The repeated expression transfers the joint threshold. Other requirements for liability remain outside this test. Model the derivation by equating their threshold results with the communal result. A false result concerns this criterion alone. -/
namespace Talmud.OneSoulAndTheCommunalThreshold
open Catalog

def paragraph9 : List String := ["יחיד", "אמר", "קרא", "(ויקרא", "ד,", "כז)", "ואם", "נפש", "וילמד", "תחתון", "מעליון:"]
def paragraph10 : List String := ["ולא", "בעבודת", "כוכבים", "עד", "שיורו:", "בעבודת", "כוכבים", "מנלן", "דת\"ר", "לפי", "שיצאה", "עבודת", "כוכבים", "לדון", "בעצמה", "יכול", "יהו", "חייבין", "אפילו", "על", "דבר", "שאין", "זדונו", "כרת", "ושגגתו", "חטאת"]
def paragraph11 : List String := ["נאמר", "כאן", "מעיני", "ונאמר", "להלן", "מעיני", "מה", "להלן", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת", "אף", "כאן", "דבר", "שזדונו", "כרת", "ושגגתו", "חטאת"]
def paragraph12 : List String := ["אשכחן", "צבור", "יחיד", "נשיא", "משיח", "מנלן", "אמר", "קרא", "(ויקרא", "ד,", "כז)", "ואם", "נפש", "אחת", "אחד", "יחיד", "ואחד", "נשיא", "ואחד", "משיח", "כולן", "בכלל", "נפש", "אחת", "הן", "וילמד", "תחתון", "מן", "העליון"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12
abbrev qualifies1404 (intentionalKaret unwittingOffering : Bool) := intentionalKaret && unwittingOffering
abbrev transfer1404 (court person king priest : Bool) := (court == person) && (person == king) && (king == priest)

theorem textualCase (k o : Bool) :
    ((words.drop 8).take 3 = ["וילמד", "תחתון", "מעליון:"] ∧
     (words.drop 20).take 6 = ["לפי", "שיצאה", "עבודת", "כוכבים", "לדון", "בעצמה"] ∧
     (words.drop 37).take 6 = ["נאמר", "כאן", "מעיני", "ונאמר", "להלן", "מעיני"]) ∧
    (qualifies1404 k o = false ↔ k = false ∨ o = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases o <;> decide

theorem consequence (p k h : Bool) :
    ((words.drop 71).take 15 = ["אחד", "יחיד", "ואחד", "נשיא", "ואחד", "משיח", "כולן", "בכלל", "נפש", "אחת", "הן", "וילמד", "תחתון", "מן", "העליון"]) ∧
    (transfer1404 false p k h = true ↔ p = false ∧ k = false ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> cases h <;> decide

end Talmud.OneSoulAndTheCommunalThreshold
