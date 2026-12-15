import VerifiedTalmud.Catalog
/-! 24a:12. With the verbal analogy, the word “hand” adds nothing; without it, the word “hand” in collection would not signify the right hand. The flags mark accepting the analogy and that “hand” is stated. Rabbi Shimon of the baraita is taken as Rabbi Shimon bar Yoḥai. Then even a stated “hand” would carry no significance on his view; the model marks the word as significant only without the analogy, so the question stands. -/
namespace Talmud.RabbiShimonAndTheHandForCollection
open Catalog

def words : List String := ["ור\"ש", "ממה", "נפשך", "אי", "אית", "ליה", "גזירה", "שוה", "כי", "לא", "נאמרה", "יד", "בקבלה", "מאי", "הוי", "ואי", "לית", "ליה", "גזירה", "שוה", "כי", "נאמרה", "יד", "בקבלה", "מאי", "הוי"]

abbrev handMatters (analogy stated : Bool) : Bool := stated && !analogy
abbrev difficult (analogy : Bool) (stated : Bool) : Bool := !(handMatters analogy stated)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 3).take 12 = ["אי", "אית", "ליה", "גזירה", "שוה", "כי", "לא", "נאמרה", "יד", "בקבלה", "מאי", "הוי"]) ∧
    (handMatters true s = false ∧ difficult true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 11 = ["ואי", "לית", "ליה", "גזירה", "שוה", "כי", "נאמרה", "יד", "בקבלה", "מאי", "הוי"]) ∧
    (handMatters false true = true ∧ handMatters false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RabbiShimonAndTheHandForCollection
