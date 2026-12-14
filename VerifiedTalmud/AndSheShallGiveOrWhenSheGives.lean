import VerifiedTalmud.Catalog
/-! 60a:16. The first flag marks Rav Huna’s reading “and she shall give”, the second that she has paid; for him it is a condition she goes on to fulfil, so she is divorced at once. On Rav Yehuda’s reading “when she gives” (first flag false), the bill is valid only once she pays. -/
namespace Talmud.AndSheShallGiveOrWhenSheGives
open Catalog

def words : List String := ["ותנן", "נמי", "גבי", "גיטין", "כי", "האי", "גוונא", "האומר", "לאשה", "הרי", "זה", "גיטך", "על", "מנת", "שתתני", "לי", "מאתים", "זוז", "הרי", "זו", "מגורשת", "והיא", "תתן", "איתמר", "רב", "הונא", "אמר", "והיא", "תתן", "רב", "יהודה", "אמר", "לכשתתן", "רב", "הונא", "אמר", "והיא", "תתן", "תנאה", "הוי", "מקיימא", "תנאה", "ואזלה", "רב", "יהודה", "אמר", "לכשתתן", "לכי", "יהיבה", "ליה", "הוא", "דהוי", "גט", "השתא", "מיהא", "לא", "הוי", "גט"]

abbrev divorcedNow (followsHuna paid : Bool) := followsHuna || paid

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 24).take 3 = ["רב", "הונא", "אמר"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 29).take 3 = ["רב", "יהודה", "אמר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 38).take 5 = ["תנאה", "הוי", "מקיימא", "תנאה", "ואזלה"]) ∧
    (divorcedNow true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 53).take 5 = ["השתא", "מיהא", "לא", "הוי", "גט"]) ∧
    (divorcedNow false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.AndSheShallGiveOrWhenSheGives
