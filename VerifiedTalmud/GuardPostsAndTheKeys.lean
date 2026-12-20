import VerifiedTalmud.Catalog
/-! 25b:1, 25b:2. The name Avtinas designates the chamber of that house. Associate the upper rooms with the first two stations, including the Chamber of the Spark. Assign the elders sleeping with the keys to the Hearth. Among these three stations their location is exactly the complement of the two upper watches. -/
namespace Talmud.GuardPostsAndTheKeys
open Catalog

def paragraph1 : List String := ["מתני׳", "בשלשה", "מקומות", "הכהנים", "שומרים", "בבית", "המקדש", "בית", "אבטינס", "בית", "הניצוץ", "בית", "המוקד", "בבית", "אבטינס", "ובבית", "הניצוץ", "היו", "עליות", "הרובים", "שומרים", "שם"]
def paragraph2 : List String := ["בית", "המוקד", "כיפה", "ובית", "הגדול", "היה", "מוקף", "רובדין", "של", "אבן", "זקני", "בית", "אב", "ישנים", "שם", "ומפתחות", "העזרה", "בידם"]
def words : List String := paragraph1 ++ paragraph2

inductive Post where
  | avtinas | spark | hearth
  deriving DecidableEq
def gallery : Post → Bool
  | .hearth => false
  | _ => true
def elders (x : Post) := decide (x = .hearth)

def inPassage (p : Person) : Bool :=
  if p = «eutinos» then decide ((words.drop 7).take 2 = ["בית", "אבטינס"]) else
  false

theorem twoUpperRooms (p : Post) :
    (inPassage «eutinos» = true ∧
     (words.drop 1).take 6 = ["בשלשה", "מקומות", "הכהנים", "שומרים", "בבית", "המקדש"]) ∧
    (gallery p = true ↔ p = .avtinas ∨ p = .spark) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem custodyOfKeys (p : Post) :
    ((words.drop 32).take 8 = ["זקני", "בית", "אב", "ישנים", "שם", "ומפתחות", "העזרה", "בידם"]) ∧
    (elders p = !gallery p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.GuardPostsAndTheKeys
