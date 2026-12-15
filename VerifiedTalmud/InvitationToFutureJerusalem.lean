import VerifiedTalmud.Catalog
/-! 75b:2. Model the visitors who wish to ascend. Invitation is an additional filter only in the future. Keep willingness fixed across worlds. Treat an invitation as sufficient for an otherwise willing visitor. -/
namespace Talmud.InvitationToFutureJerusalem
open Catalog

def words : List String := ["מאי", "(ישעיהו", "ד,", "ה)", "ועל", "מקראיה", "אמר", "רבה", "א\"ר", "יוחנן", "לא", "כירושלים", "של", "עולם", "הזה", "ירושלים", "של", "עולם", "הבא", "ירושלים", "של", "עולם", "הזה", "כל", "הרוצה", "לעלות", "עולה", "של", "עולם", "הבא", "אין", "עולין", "אלא", "המזומנין", "לה"]

abbrev entry (future willing invited : Bool) := willing && (!future || invited)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 6).take 2 = ["אמר", "רבה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 19).take 8 = ["ירושלים", "של", "עולם", "הזה", "כל", "הרוצה", "לעלות", "עולה"]) ∧
    (entry false true i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (w i : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 8 = ["של", "עולם", "הבא", "אין", "עולין", "אלא", "המזומנין", "לה"]) ∧
    ((entry false w i = true ∧ entry true w i = false) ↔ (w = true ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.InvitationToFutureJerusalem
