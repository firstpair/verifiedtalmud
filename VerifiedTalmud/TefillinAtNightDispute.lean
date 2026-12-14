import VerifiedTalmud.Catalog
/-! 96a:11. A true flag marks night. Rabbi Natan leaves the choice to the one who is awake. The second view is that of Yonatan the Kitonite, who has no catalog entry. -/
namespace Talmud.TefillinAtNightDispute
open Catalog

def words : List String := ["אלא", "האי", "תנא", "הוא", "דתניא", "הניעור", "בלילה", "רצה", "חולץ", "רצה", "מניח", "דברי", "רבי", "נתן", "יונתן", "הקיטוני", "אומר", "אין", "מניחין", "תפילין", "בלילה", "מדלילה", "לתנא", "קמא", "זמן", "תפילין", "שבת", "נמי", "זמן", "תפילין"]

abbrev natanAllows (_night : Bool) := true
abbrev kitoniAllows (night : Bool) := !night

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-habavli» then decide ((words.drop 13).take 1 = ["נתן"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 5).take 9 = ["הניעור", "בלילה", "רצה", "חולץ", "רצה", "מניח", "דברי", "רבי", "נתן"]) ∧
    (natanAllows n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 17).take 4 = ["אין", "מניחין", "תפילין", "בלילה"]) ∧
    (natanAllows n ≠ kitoniAllows n ↔ n = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.TefillinAtNightDispute
