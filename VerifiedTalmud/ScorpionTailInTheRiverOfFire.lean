import VerifiedTalmud.Catalog
/-! 58b:13. The first flag marks the tail of Scorpio resting in the River of Fire, the second being stung. For one who is stung, survival depends on the tail resting in the river. The flags are as before. God asks Job whether he can bind the Pleiades or loosen Orion, the order of heat and cold among the stars; one who is not stung is unaffected either way. -/
namespace Talmud.ScorpionTailInTheRiverOfFire
open Catalog

def words : List String := ["וגמירי", "אי", "לאו", "עוקצא", "דעקרבא", "דמנח", "בנהר", "דינור", "כל", "מאן", "דהוה", "טריקא", "ליה", "עקרבא", "לא", "הוה", "חיי", "והיינו", "דקאמר", "ליה", "רחמנא", "לאיוב", "(איוב", "לח,", "לא)", "התקשר", "מעדנות", "כימה", "או", "מושכות", "כסיל", "תפתח"]

abbrev survives (tailInRiver stung : Bool) : Bool := tailInRiver || !stung

def inPassage (p : Person) : Bool :=
  if p = «job-of-uz» then decide ((words.drop 21).take 1 = ["לאיוב"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «job-of-uz» = true ∧
     (words.drop 1).take 7 = ["אי", "לאו", "עוקצא", "דעקרבא", "דמנח", "בנהר", "דינור"]) ∧
    (survives t true = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «job-of-uz» = true ∧
     (words.drop 17).take 5 = ["והיינו", "דקאמר", "ליה", "רחמנא", "לאיוב"]) ∧
    (survives t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ScorpionTailInTheRiverOfFire
