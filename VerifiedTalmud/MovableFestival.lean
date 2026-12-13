import VerifiedTalmud.Catalog
/-! 11b:10. The festival of the Arab merchants is treated separately because it has no fixed date. -/
namespace Talmud.MovableFestival
open Catalog

def words : List String := ["אמר", "שמואל", "בגולה", "אינו", "אסור", "אלא", "יום", "אידם", "בלבד", "ויום", "אידם", "נמי", "מי", "אסיר", "והא", "רב", "יהודה", "שרא", "ליה", "לרב", "ברונא", "לזבוני", "חמרא", "ולרב", "גידל", "לזבוני", "חיטין", "בחגתא", "דטייעי", "שאני", "חגתא", "דטייעי", "דלא", "קביעא:"]

def commodity (p : Person) := if p = «rav-berona» then words[22]? else
  if p = «rav-giddel» then words[26]? else none
def exceptionReason (p : Person) := if p = «rav-yehudah-b-yechezkel» then words.drop 29 else []
def limited (p : Person) := if p = «shmuel-(amora)» then (words.drop 6).take 3 else []
theorem sales : commodity «rav-berona» = some "חמרא" ∧ commodity «rav-giddel» = some "חיטין" ∧
    words[17]? = some "שרא" := by decide
theorem scope : limited «shmuel-(amora)» = ["יום","אידם","בלבד"] ∧
    exceptionReason «rav-yehudah-b-yechezkel» = ["שאני","חגתא","דטייעי","דלא","קביעא:"] := by decide

end Talmud.MovableFestival
