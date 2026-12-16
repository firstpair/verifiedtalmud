import VerifiedTalmud.Catalog
/-! 169b:12. The first reading makes continued possession of the document a condition. The Sages leave the recipient’s gift intact. Assume the gift was completed and only the status of the deed varies. Rav Asi explains the first view as a grant for the duration of possession. -/
namespace Talmud.ReturningTheGiftDeedAndTheLand
open Catalog

def words : List String := ["רשב\"ג", "אומר", "הנותן", "מתנה", "לחבירו", "והחזיר", "לו", "את", "השטר", "חזרה", "מתנתו", "וחכ\"א", "מתנתו", "קיימת:", "מאי", "טעמא", "דרשב\"ג", "אמר", "רב", "אסי", "נעשה", "כאומר", "לו", "שדה", "זו", "נתונה", "לך", "כל", "זמן", "שהשטר", "בידך"]

abbrev retains121 (conditional returned : Bool) := !conditional || !returned

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 1 = ["רשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 0).take 2 = ["רשב\"ג", "אומר"] ∧
     (words.drop 5).take 9 = ["והחזיר", "לו", "את", "השטר", "חזרה", "מתנתו", "וחכ\"א", "מתנתו", "קיימת:"]) ∧
    (retains121 true true = false ∧ retains121 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 20).take 11 = ["נעשה", "כאומר", "לו", "שדה", "זו", "נתונה", "לך", "כל", "זמן", "שהשטר", "בידך"]) ∧
    (retains121 true r ≠ retains121 false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReturningTheGiftDeedAndTheLand
