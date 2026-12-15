import VerifiedTalmud.Catalog
/-! 140a:15. Rav Kahana’s numbered identity is unspecified. Isolate the suitability test and hold other conditions fixed. Use the same condition for the current case. Suitability for both does not mean suitability only for dogs. -/
namespace Talmud.EggsFitOnlyForDogs
open Catalog

def words : List String := ["כדאמר", "רב", "כהנא", "(דברים", "כב,", "ז)", "תקח", "לך", "ולא", "לכלביך", "הכא", "נמי", "תקח", "לך", "ולא", "לכלביך"]

abbrev passes (forPerson forDog : Bool) := (forPerson || forDog) && !(forDog && !forPerson)

theorem textualCase (d : Bool) :
    ((words.drop 0).take 3 = ["כדאמר", "רב", "כהנא"] ∧
     (words.drop 6).take 4 = ["תקח", "לך", "ולא", "לכלביך"]) ∧
    (passes false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p d : Bool) :
    ((words.drop 10).take 6 = ["הכא", "נמי", "תקח", "לך", "ולא", "לכלביך"]) ∧
    (passes p d = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

end Talmud.EggsFitOnlyForDogs
