import VerifiedTalmud.Catalog
/-! 12b:23. The first flag marks that Moses had been born, the second that she prophesied. The report is from Rav, transmitted by Rav Amram or Rav Naḥman; the transmitters are left unnamed. While she was the sister of Aaron alone, before Moses was born. -/
namespace Talmud.SisterOfAaronNotOfMoses
open Catalog

def words : List String := ["(שמות", "טו,", "כ)", "ותקח", "מרים", "הנביאה", "אחות", "אהרן", "וגו'", "אחות", "אהרן", "ולא", "אחות", "משה", "אמר", "רב", "עמרם", "אמר", "רב", "ואמרי", "לה", "אמר", "רב", "נחמן", "אמר", "רב", "מלמד", "שהיתה", "מתנבאה", "כשהיא", "אחות", "אהרן"]

abbrev prophesiedEarly (mosesBorn prophesied : Bool) : Bool := prophesied && !mosesBorn

def inPassage (p : Person) : Bool :=
  if p = «miriam» then decide ((words.drop 4).take 1 = ["מרים"]) else
  if p = «aaron» then decide ((words.drop 7).take 1 = ["אהרן"]) else
  if p = «moses» then decide ((words.drop 13).take 1 = ["משה"]) else
  if p = «rav» then decide ((words.drop 15).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «miriam» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 5 = ["אחות", "אהרן", "ולא", "אחות", "משה"]) ∧
    (prophesiedEarly false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «miriam» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «rav» = true ∧
     (words.drop 26).take 6 = ["מלמד", "שהיתה", "מתנבאה", "כשהיא", "אחות", "אהרן"]) ∧
    (prophesiedEarly true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SisterOfAaronNotOfMoses
