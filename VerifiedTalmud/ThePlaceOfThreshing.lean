import VerifiedTalmud.Catalog
/-! 41b:13–14. The first flag marks blood that has reached that place, the second blood that has come out. Reaching it already renders the woman impure. She is impure when the blood is inside as when it is outside, and the baraita extends this from the menstruating woman to the zava. The flags mark the two cases. -/
namespace Talmud.ThePlaceOfThreshing
open Catalog

def paragraph13 : List String := ["במתניתא", "תנא", "מקום", "דישה", "מאי", "מקום", "דישה", "אמר", "רב", "יהודה", "מקום", "שהשמש", "דש"]
def paragraph14 : List String := ["תנו", "רבנן", "בבשרה", "מלמד", "שמטמאה", "בפנים", "כבחוץ", "ואין", "לי", "אלא", "נדה", "זבה", "מנין", "ת\"ל", "זובה", "בבשרה"]

def words : List String := paragraph13 ++ paragraph14
abbrev reached (threshingPlace outside : Bool) : Bool := threshingPlace || outside
abbrev impure (niddah zava : Bool) : Bool := niddah || zava

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 10).take 3 = ["מקום", "שהשמש", "דש"]) ∧
    (reached true o = true ∧ reached false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (n z : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 16).take 4 = ["מלמד", "שמטמאה", "בפנים", "כבחוץ"]) ∧
    (impure n true = true ∧ impure true z = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases z <;> decide

end Talmud.ThePlaceOfThreshing
