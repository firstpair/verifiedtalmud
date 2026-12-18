import VerifiedTalmud.Catalog
/-! 93a:14. Continue Rav Ashi’s argument for Shmuel in 93a:13. Under the assumption that Torah law gives no permission, a local permission reproduces the earlier intermediate category. The inference extends the denial for unfinished work to orchard guards. Test only the two grounds for permission under discussion. -/
namespace Talmud.TheSecondClauseAndTheOrchardWatchman
open Catalog

def words : List String := ["אימא", "סיפא", "ואלו", "שאינן", "אוכלין", "מאי", "אינן", "אוכלין", "אילימא", "שאין", "אוכלין", "מן", "התורה", "אלא", "מהלכות", "מדינה", "היינו", "רישא", "אלא", "לאו", "שאין", "אוכלין", "לא", "מן", "התורה", "ולא", "מהלכות", "מדינה", "ומאי", "ניהו", "עושה", "במחובר", "לקרקע", "בשעה", "שאין", "גמר", "מלאכה", "וכל", "שכן", "שומרי", "גנות", "ופרדסות:"]

abbrev permission1618 (torah localRule : Bool) := torah || localRule
def inPassage (p : Person) : Bool := [«rav-ashi»,«shmuel-(amora)»].contains p

theorem textualCase (l : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 8).take 10 = ["אילימא", "שאין", "אוכלין", "מן", "התורה", "אלא", "מהלכות", "מדינה", "היינו", "רישא"]) ∧
    (permission1618 false l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t l : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 18).take 10 = ["אלא", "לאו", "שאין", "אוכלין", "לא", "מן", "התורה", "ולא", "מהלכות", "מדינה"] ∧
     (words.drop 37).take 5 = ["וכל", "שכן", "שומרי", "גנות", "ופרדסות:"]) ∧
    (permission1618 t l = false ↔ t = false ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

end Talmud.TheSecondClauseAndTheOrchardWatchman
