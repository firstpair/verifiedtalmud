import VerifiedTalmud.Catalog
/-! 66b:7. Distinguish the cited precedent from the ruling and its rationale. -/
namespace Talmud.PaternalPrestige
open Catalog

def words : List String := ["אמר", "רבא", "אמר", "רב", "נחמן", "הלכה", "כרב", "יהודה", "א\"ל", "רבא", "לרב", "נחמן", "והתניא", "כותיה", "דר'", "אמי", "אע\"ג", "דתניא", "כותיה", "דר'", "אמי", "מסתברא", "טעמא", "דרב", "יהודה", "משום", "שבח", "בית", "אביה"]

def authority (p : Person) := if p = «rav-yehudah-b-yechezkel» then words[7]? else
  if p = «rabbi-ammi» then words[15]? else none
def reply (p : Person) := if p = «rav-nachman-b-yaakov» then words.drop 16 else []
theorem concession : (reply «rav-nachman-b-yaakov»)[4]? = authority «rabbi-ammi» ∧
    authority «rabbi-ammi» = some "אמי" ∧ authority «rabbi-ammi» ≠ authority «rav-yehudah-b-yechezkel» := by decide
theorem preference : (reply «rav-nachman-b-yaakov»)[8]? = authority «rav-yehudah-b-yechezkel» ∧ authority «rav-yehudah-b-yechezkel» = some "יהודה" ∧
    (reply «rav-nachman-b-yaakov»).drop 10 = ["שבח","בית","אביה"] := by decide

end Talmud.PaternalPrestige
