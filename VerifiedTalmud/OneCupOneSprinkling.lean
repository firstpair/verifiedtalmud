import VerifiedTalmud.Catalog
/-! 34b:18. Count one cup and one sprinkling. The flag records whether correcting it remains in the person’s power. -/
namespace Talmud.OneCupOneSprinkling
open Catalog

def words : List String := ["ושמעינן", "ליה", "דאמר", "כל", "שבידו", "לא", "הוי", "דחוי", "דתניא", "רבי", "יהודה", "אומר", "כוס", "אחד", "היה", "ממלא", "מדם", "התערובת", "וזורקו", "זריקה", "אחת", "כנגד", "היסוד", "ש\"מ", "כל", "שבידו", "לא", "הוי", "דחוי", "ש\"מ"]

abbrev rejected (inHisPower : Bool) := !inHisPower

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  false

theorem textualCase (c s : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 11 = ["כוס", "אחד", "היה", "ממלא", "מדם", "התערובת", "וזורקו", "זריקה", "אחת", "כנגד", "היסוד"]) ∧
    (c = 1 → s = 1 → c + s = 2 ∧ c = s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 3).take 5 = ["כל", "שבידו", "לא", "הוי", "דחוי"]) ∧
    (rejected p = false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.OneCupOneSprinkling
