import VerifiedTalmud.Catalog
/-! 9a:18. Verse 1 is “then both it and its substitute”, verse 2 “an animal for an animal”. Initially he cited the first. ר״ש here is the Tanna Rabbi Shimon, taken as shimon-bar-yochai. The flag says he saw the Rabbis derive from verse 2. Then he said his reason can be learned from there too. -/
namespace Talmud.RabbiShimonOnItAndItsSubstitute
open Catalog

def words : List String := ["מעיקרא", "אמר", "להן", "ר\"ש", "מן", "והיה", "הוא", "ותמורתו", "וכי", "חזא", "דדרשי", "רבנן", "מבהמה", "בבהמה", "אמר", "להם", "איהו", "מהתם", "נמי", "מצינן", "למילף", "טעמא", "דידי"]

abbrev source (initially : Bool) : Nat := if initially then 1 else 2
abbrev alsoFromThere (sawRabbis : Bool) (rabbisVerse : Nat) : Bool := sawRabbis && decide (rabbisVerse = 2)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["ר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 4).take 4 = ["מן", "והיה", "הוא", "ותמורתו"]) ∧
    (source true = 1 ∧ source false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 17).take 6 = ["מהתם", "נמי", "מצינן", "למילף", "טעמא", "דידי"]) ∧
    (alsoFromThere true 2 = true ∧ alsoFromThere s 1 = false ∧ alsoFromThere false 2 = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiShimonOnItAndItsSubstitute
