import VerifiedTalmud.Catalog
/-! 55b:23. First flag: the resident is a Torah scholar; second: the city has vegetables. A scholar may not live in a city without vegetables. One part in five hundred; the number is from the baraita that challenges Rav Huna. -/
namespace Talmud.CityWithoutVegetables
open Catalog

def words : List String := ["אמר", "רב", "הונא", "כל", "עיר", "שאין", "בה", "ירק", "אין", "תלמיד", "חכם", "רשאי", "לדור", "בה", "למימרא", "דירק", "מעליא", "והתניא", "שלשה", "מרבין", "את", "הזבל", "וכופפין", "את", "הקומה", "ונוטלין", "אחד", "מחמש", "מאות", "ממאור", "עיניו", "של", "אדם", "ואלו", "הן"]

abbrev mayLive (scholar hasVegetables : Bool) : Bool := !scholar || hasVegetables
abbrev sightTaken : Nat := 500

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 11 = ["כל", "עיר", "שאין", "בה", "ירק", "אין", "תלמיד", "חכם", "רשאי", "לדור", "בה"]) ∧
    (mayLive true false = false ∧ mayLive true true = true ∧ mayLive false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (n : Nat) :
    (inPassage «rav-huna» = true ∧
     (words.drop 25).take 8 = ["ונוטלין", "אחד", "מחמש", "מאות", "ממאור", "עיניו", "של", "אדם"]) ∧
    (sightTaken = 500 ∧ (n * sightTaken = 1000 → n = 2)) := by
  refine ⟨by decide, ?_⟩
  unfold sightTaken
  omega

end Talmud.CityWithoutVegetables
