import VerifiedTalmud.Catalog
/-! 54b:4. Ravin reports two opinions of Rabbi Yishmael son of Rabbi Yose and the sages without identifying each speaker. -/
namespace Talmud.ExchangeOfExchange
open Catalog

def words : List String := ["כי", "אתא", "רבין", "אמר", "פליגו", "בה", "רבי", "ישמעאל", "ב\"ר", "יוסי", "ורבנן", "חד", "אמר", "חליפין", "אסורין", "חליפי", "חליפין", "מותרין", "וחד", "אמר", "אפילו", "חליפי", "חליפין", "נמי", "אסורין"]

def named (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 2).take 1 = ["רבין"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 6).take 2 = ["רבי", "ישמעאל"]) else
  false
def forbidden (strict twice : Bool) := !twice || strict

theorem first (s : Bool) :
    named «ravin» = true ∧
    named «rabbi-yishmael-b-yose» = true ∧
    (words.drop 13).take 2 = ["חליפין", "אסורין"] ∧
    (words.drop 20).take 5 = ["אפילו", "חליפי", "חליפין", "נמי", "אסורין"] ∧
    (forbidden s false = true) := by
  cases s <;> decide

theorem second (t : Bool) :
    named «ravin» = true ∧
    named «rabbi-yishmael-b-yose» = true ∧
    (words.drop 15).take 3 = ["חליפי", "חליפין", "מותרין"] ∧
    (words.drop 21).take 4 = ["חליפי", "חליפין", "נמי", "אסורין"] ∧
    (forbidden false t ≠ forbidden true t ↔ t = true) := by
  cases t <;> decide

end Talmud.ExchangeOfExchange
