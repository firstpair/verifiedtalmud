import VerifiedTalmud.Catalog
/-! 58a:11. The first flag marks a guard hired for a week or longer, the second that a kinyan was made with him; Rav Sheshet requires the kinyan. Rabbi Yoḥanan says the same: only when a kinyan was made; the second flag marks it. -/
namespace Talmud.RavShehetSaysWhenKinyanWasMade
open Catalog

def words : List String := ["א\"ל", "מידי", "שמיע", "לך", "בהא", "א\"ל", "הכי", "אמר", "רב", "ששת", "בשקנו", "מידו", "וכן", "א\"ר", "יוחנן", "בשקנו", "מידו:"]

abbrev responsibleOnShabbat (hiredLongTerm kinyanMade : Bool) : Bool := hiredLongTerm && kinyanMade

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 8).take 2 = ["רב", "ששת"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 1 = ["יוחנן"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 6).take 6 = ["הכי", "אמר", "רב", "ששת", "בשקנו", "מידו"]) ∧
    (responsibleOnShabbat true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 2 = ["יוחנן", "בשקנו"]) ∧
    (responsibleOnShabbat h true = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.RavShehetSaysWhenKinyanWasMade
