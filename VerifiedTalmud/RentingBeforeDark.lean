import VerifiedTalmud.Catalog
/-! 66a:1. First flag: the rental took place while it was still day; second: renting from a gentile is treated like establishing an eiruv. He praised renting in that case. The same flags. Since renting is like an eiruv, which must be set while it is day, a rental after dark would be invalid; Rabbi Yoḥanan’s approval of the case seemed to contradict this. -/
namespace Talmud.RentingBeforeDark
open Catalog

def words : List String := ["יפה", "עשיתם", "ששכרתם", "תהו", "בה", "נהרדעי", "ומי", "א\"ר", "יוחנן", "הכי", "והא\"ר", "יוחנן", "שוכר", "כמערב", "דמי", "מאי", "לאו", "מה", "מערב", "מבעוד", "יום", "אף", "שוכר", "מבעוד", "יום"]

abbrev rentValid (beforeDark likeEruv : Bool) : Bool := !likeEruv || beforeDark

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 1 = ["יוחנן"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["יפה", "עשיתם", "ששכרתם"]) ∧
    (rentValid true true = true ∧ rentValid true e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 3 = ["שוכר", "כמערב", "דמי"]) ∧
    (rentValid false true = false ∧ rentValid false false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.RentingBeforeDark
