import VerifiedTalmud.Catalog
/-! 149b:13. Use the standard values for the three letters occurring in this word only. Compare each individual contribution with the computed total. -/
namespace Talmud.RavGematriaArel
open Catalog

def words : List String := ["ואמר", "רב", "יהודה", "אמר", "רב", "בשעה", "שביקש", "אותו", "רשע", "לעשות", "לאותו", "צדיק", "כך", "נמשכה", "ערלתו", "שלש", "מאות", "אמה", "והיתה", "מחזרת", "על", "כל", "המסיבה", "כולה", "שנאמר", "שבעת", "קלון", "מכבוד", "שתה", "גם", "אתה", "והערל", "ערל", "בגימטריא", "שלש", "מאות", "הוי"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def term := letters (words.getD 32 "")
def weight (c : Char) : Nat := if c = 'ע' then 70 else if c = 'ר' then 200 else if c = 'ל' then 30 else 0

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 1).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 32).take 5 = ["ערל", "בגימטריא", "שלש", "מאות", "הוי"]) ∧
    (term.length = 3 ∧ (term.map weight).sum = 300) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 3 = ["שלש", "מאות", "אמה"]) ∧
    (term.filter (fun c => decide (3 * weight c = 2 * (term.map weight).sum)) = ['ר']) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavGematriaArel
