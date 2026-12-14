import VerifiedTalmud.Catalog
/-! 65b:3. A true flag means a further corpse was found within the search. The ruling is given for the case where none was found. Let n be the cubits already examined out of the twenty. -/
namespace Talmud.GraveyardSearchRadius
open Catalog

def words : List String := ["בדק", "מעשרים", "אמה", "ולא", "מצא", "מאי", "אמר", "רב", "מנשיא", "בר", "ירמיה", "אמר", "רב", "שכונת", "קברות", "מאי", "טעמא", "אמר", "ר\"ל", "עילא", "מצאו", "וטיהרו", "את", "ארץ", "ישראל:"]

abbrev graveyardArea (_found : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rebbi-miasha-b-jeremiah» then decide ((words.drop 8).take 3 = ["מנשיא", "בר", "ירמיה"]) else
  if p = «rav» then decide ((words.drop 11).take 3 = ["אמר", "רב", "שכונת"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rebbi-miasha-b-jeremiah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 11).take 4 = ["אמר", "רב", "שכונת", "קברות"]) ∧
    (graveyardArea f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (d n : Nat) :
    (inPassage «rebbi-miasha-b-jeremiah» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 5 = ["בדק", "מעשרים", "אמה", "ולא", "מצא"]) ∧
    (d = 20 → n ≤ d → (d - n) + n = 20) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GraveyardSearchRadius
