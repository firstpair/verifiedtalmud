import VerifiedTalmud.Catalog
/-! 13a:5–6. Forty se’a purify, but forty se’a less a kortov do not; the measures are exact. seah counts the se’a in the bath. A cloth three by three handbreadths becomes impure by treading; less one thread it does not. side is the side in handbreadths. -/
namespace Talmud.FortySeaLessAKortov
open Catalog

def paragraph5 : List String := ["בארבעים", "סאה", "הוא", "טובל", "בארבעים", "סאה", "חסר", "קורטוב", "אינו", "יכול", "לטבול", "בהן", "כביצה", "מטמא", "טומאת", "אוכלין", "כביצה", "חסר", "שומשום", "אינו", "מטמא", "טומאת", "אוכלין"]
def paragraph6 : List String := ["שלשה", "על", "שלשה", "מטמא", "מדרס", "שלשה", "על", "שלשה", "חסר", "נימא", "אחת", "אינו", "מטמא", "מדרס"]

def words : List String := paragraph5 ++ paragraph6
abbrev immerses (seah : Nat) (lessKortov : Bool) : Bool := decide (40 ≤ seah) && !lessKortov
abbrev treadingImpure (side : Nat) (lessThread : Bool) : Bool := decide (3 ≤ side) && !lessThread

theorem textualCase (s : Nat) :
    ((words.drop 0).take 12 = ["בארבעים", "סאה", "הוא", "טובל", "בארבעים", "סאה", "חסר", "קורטוב", "אינו", "יכול", "לטבול", "בהן"]) ∧
    (immerses (40 + s) false = true ∧ immerses 40 true = false ∧ immerses 39 false = false) := by
  refine ⟨by decide, ?_⟩
  simp [immerses]

theorem consequence (s : Nat) :
    ((words.drop 28).take 9 = ["שלשה", "על", "שלשה", "חסר", "נימא", "אחת", "אינו", "מטמא", "מדרס"]) ∧
    (treadingImpure (3 + s) false = true ∧ treadingImpure 3 true = false ∧ treadingImpure 2 false = false) := by
  refine ⟨by decide, ?_⟩
  simp [treadingImpure]

end Talmud.FortySeaLessAKortov
