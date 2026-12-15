import VerifiedTalmud.Catalog
/-! 10a:2. The first flag says the groom prepared a feast, the second that a false claim would waste it. Rava: a man does not toil over a feast and then lose it. Same flags. Rava relies on a presumption; without the feast there is no presumption. -/
namespace Talmud.NoOneWastesHisWeddingFeast
open Catalog

def words : List String := ["אמר", "רבא", "חזקה", "אין", "אדם", "טורח", "בסעודה", "ומפסידה"]

abbrev seriousIntent (preparedFeast wouldLoseIt : Bool) : Bool := preparedFeast && wouldLoseIt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 6 = ["חזקה", "אין", "אדם", "טורח", "בסעודה", "ומפסידה"]) ∧
    (seriousIntent true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["אמר", "רבא", "חזקה"]) ∧
    (seriousIntent false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.NoOneWastesHisWeddingFeast
