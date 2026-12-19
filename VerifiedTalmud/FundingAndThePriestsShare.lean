import VerifiedTalmud.Catalog
/-! 51b:3–4. Treat the rejected reading as a prospective direction alone. With no other defect, repetition makes the funding source essential even retrospectively. Model the divine grant from Aaron’s treasury as a distinct source of interest. This defeats an inference from funding alone, leaving the substitution dispute open. -/
namespace Talmud.FundingAndThePriestsShare
open Catalog

def paragraph3 : List String := ["יכול", "לא", "יביא", "ואם", "הביא", "כשר", "ת\"ל", "שוב", "(ויקרא", "טז,", "ו)", "אשר", "לו", "שנה", "הכתוב", "עליו", "לעכב"]
def paragraph4 : List String := ["וליטעמיך", "אחיו", "הכהנים", "אי", "לאו", "דקנו", "בגויה", "היכי", "מכפר", "להו", "אלא", "שאני", "בי", "גזא", "דאהרן", "דאפקריה", "רחמנא", "גבי", "אחיו", "הכהנים", "הכא", "[גבי", "תמורה]", "נמי", "שאני", "בי", "גזא", "דאהרן", "דאפקריה", "רחמנא", "גבי", "אחיו", "הכהנים"]

def words : List String := paragraph3 ++ paragraph4
def context51bp4 : List String := ["וליטעמיך", "אחיו", "הכהנים", "אי", "לאו", "דקנו", "בגויה", "היכי", "מכפר", "להו", "אלא", "שאני", "בי", "גזא", "דאהרן", "דאפקריה", "רחמנא", "גבי", "אחיו", "הכהנים", "הכא", "[גבי", "תמורה]", "נמי", "שאני", "בי", "גזא", "דאהרן", "דאפקריה", "רחמנא", "גבי", "אחיו", "הכהנים"]
def context51bp2 : List String := ["דתניא", "אשר", "לו", "משלו", "הוא", "מביא", "ולא", "משל", "ציבור", "יכול", "לא", "יביא", "משל", "ציבור", "שאין", "הציבור", "מתכפרין", "בו", "אבל", "יביא", "משל", "אחיו", "הכהנים", "שהרי", "אחיו", "הכהנים", "מתכפרים", "בו", "ת\"ל", "אשר", "לו"]
inductive Donor where
  | priest | colleagues | community
  deriving DecidableEq
def qualifies (strict : Bool) (d : Donor) := !strict || d == .priest
def interest (d : Donor) (grant : Bool) := d == .colleagues || (d == .priest && grant)
def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((context51bp4.drop 12).take 3 = ["בי", "גזא", "דאהרן"]) else
  false

theorem textualCase (d : Donor) :
    ((words.drop 0).take 6 = ["יכול", "לא", "יביא", "ואם", "הביא", "כשר"] ∧
     (words.drop 13).take 4 = ["שנה", "הכתוב", "עליו", "לעכב"]) ∧
    (((context51bp2.drop 3).take 6 = ["משלו", "הוא", "מביא", "ולא", "משל", "ציבור"] ∧ (context51bp2.drop 18).take 10 = ["אבל", "יביא", "משל", "אחיו", "הכהנים", "שהרי", "אחיו", "הכהנים", "מתכפרים", "בו"]) ∧ (qualifies false d ≠ qualifies true d ↔ d = .community ∨ d = .colleagues)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Donor) (grant : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 20).take 7 = ["אי", "לאו", "דקנו", "בגויה", "היכי", "מכפר", "להו"] ∧
     (words.drop 28).take 6 = ["שאני", "בי", "גזא", "דאהרן", "דאפקריה", "רחמנא"]) ∧
    ((qualifies true d = true ∧ interest d grant = true) ↔ d = .priest ∧ grant = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases grant <;> decide

end Talmud.FundingAndThePriestsShare
