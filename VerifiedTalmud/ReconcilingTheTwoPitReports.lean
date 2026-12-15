import VerifiedTalmud.Catalog
/-! 27b:15. Use Rav Huna’s preceding distinction between a listener inside who hears the initial sound and one outside hearing only an echo. Assume direct hearing inside. For the outside listener vary whether the shofar itself was heard. -/
namespace Talmud.ReconcilingTheTwoPitReports
open Catalog

def words : List String := ["תניא", "נמי", "הכי", "התוקע", "לתוך", "הבור", "או", "לתוך", "הדות", "יצא", "והתנן", "לא", "יצא", "אלא", "לאו", "שמע", "מינה", "כדרב", "הונא", "ש\"מ"]

abbrev fulfilled (inside directSound : Bool) := inside || directSound

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 17).take 2 = ["כדרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 7 = ["התוקע", "לתוך", "הבור", "או", "לתוך", "הדות", "יצא"] ∧
     (words.drop 10).take 3 = ["והתנן", "לא", "יצא"]) ∧
    (fulfilled true true = true ∧ fulfilled false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 13).take 7 = ["אלא", "לאו", "שמע", "מינה", "כדרב", "הונא", "ש\"מ"]) ∧
    (fulfilled false d ≠ fulfilled true true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ReconcilingTheTwoPitReports
