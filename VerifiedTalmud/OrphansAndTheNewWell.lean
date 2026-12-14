import VerifiedTalmud.Catalog
/-! 8a:6. The flags record that the levy was collected and that the well yielded water. Either no levy or a dry well leaves them with their money under Rav Pappa’s answer. -/
namespace Talmud.OrphansAndTheNewWell
open Catalog

def words : List String := ["רב", "פפא", "רמא", "כריא", "חדתא", "איתמי", "א\"ל", "רב", "שישא", "בריה", "דרב", "אידי", "לרב", "פפא", "ודילמא", "לא", "מידויל", "אמר", "ליה", "מישקל", "שקילנא", "מנייהו", "אי", "מידויל", "מידויל", "ואי", "לא", "מהדרנא", "לה", "ניהלייהו"]

abbrev kept (collected water : Bool) := collected && water

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 8).take 4 = ["שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 22).take 8 = ["אי", "מידויל", "מידויל", "ואי", "לא", "מהדרנא", "לה", "ניהלייהו"]) ∧
    (kept true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (c w : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 2).take 4 = ["רמא", "כריא", "חדתא", "איתמי"]) ∧
    (kept c w = false ↔ c = false ∨ w = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.OrphansAndTheNewWell
