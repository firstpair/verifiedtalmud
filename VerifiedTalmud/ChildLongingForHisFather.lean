import VerifiedTalmud.Catalog
/-! 141b:27. The first flag marks a stone in the child’s hand, the second that the child longs for his father. The mishna permits it. The flags are as before. They explain the mishna as a child who longs for his father, who would fall ill if not picked up; otherwise the stone would forbid it. -/
namespace Talmud.ChildLongingForHisFather
open Catalog

def words : List String := ["תנן", "נוטל", "אדם", "את", "בנו", "והאבן", "בידו", "אמרי", "דבי", "רבי", "ינאי", "בתינוק", "שיש", "לו", "גיעגועין", "על", "אביו"]

abbrev mayTake (stoneInHand longing : Bool) : Bool := !stoneInHand || longing

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 9).take 2 = ["רבי", "ינאי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 1).take 6 = ["נוטל", "אדם", "את", "בנו", "והאבן", "בידו"]) ∧
    (mayTake false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 11).take 6 = ["בתינוק", "שיש", "לו", "גיעגועין", "על", "אביו"]) ∧
    (mayTake true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ChildLongingForHisFather
