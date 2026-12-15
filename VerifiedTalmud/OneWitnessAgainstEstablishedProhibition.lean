import VerifiedTalmud.Catalog
/-! 88a:3–4. The flags mark an established presumption of prohibition and a matter of forbidden relations. Here the married woman’s prohibition is established, and such a matter needs two witnesses. The flags mark a definite prohibition and that two witnesses would be believed. There, not even a hundred are believed; here two are, so one should be too. -/
namespace Talmud.OneWitnessAgainstEstablishedProhibition
open Catalog

def paragraph3 : List String := ["מי", "דמי", "התם", "לא", "איתחזק", "איסורא", "הכא", "איתחזק", "איסורא", "דאשת", "איש", "ואין", "דבר", "שבערוה", "פחות", "משנים"]
def paragraph4 : List String := ["הא", "לא", "דמיא", "אלא", "לחתיכה", "דודאי", "חלב", "ואתא", "עד", "אחד", "ואמר", "ברי", "לי", "דשומן", "הוה", "דלא", "מהימן", "מי", "דמי", "התם", "אפי'", "אתו", "בי", "מאה", "לא", "מהימני", "הכא", "כיון", "דכי", "אתו", "בי", "תרי", "מהימני", "חד", "נמי", "להימניה", "מידי", "דהוה", "אטבל", "הקדש", "וקונמות"]

def words : List String := paragraph3 ++ paragraph4
abbrev oneBelieved (presumedForbidden ervah : Bool) : Bool := !(presumedForbidden && ervah)
abbrev believedHere (definitelyForbidden pairBelieved : Bool) : Bool := !definitelyForbidden && pairBelieved

theorem textualCase (e : Bool) :
    ((words.drop 6).take 10 = ["הכא", "איתחזק", "איסורא", "דאשת", "איש", "ואין", "דבר", "שבערוה", "פחות", "משנים"]) ∧
    (oneBelieved true true = false ∧ oneBelieved false e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (p : Bool) :
    ((words.drop 35).take 7 = ["התם", "אפי'", "אתו", "בי", "מאה", "לא", "מהימני"]) ∧
    (believedHere true p = false ∧ believedHere false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OneWitnessAgainstEstablishedProhibition
