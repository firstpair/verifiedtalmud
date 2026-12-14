import VerifiedTalmud.Catalog
/-! 45b:11. The flag records that the husband had relations with his wife. Compare flogging and the fine of one hundred sela under Rabbi Yehuda’s rule. -/
namespace Talmud.SlandererFineCondition
open Catalog

def words : List String := ["תנו", "רבנן", "המוציא", "שם", "רע", "לוקה", "ונותן", "מאה", "סלע", "רבי", "יהודה", "אומר", "ללקות", "לוקה", "מכל", "מקום", "מאה", "סלע", "בעל", "נותן", "לא", "בעל", "אינו", "נותן"]

abbrev pays (relations : Bool) := relations
abbrev lashed (_relations : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 10).take 1 = ["יהודה"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 12).take 4 = ["ללקות", "לוקה", "מכל", "מקום"]) ∧
    (lashed a = lashed b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 8 = ["מאה", "סלע", "בעל", "נותן", "לא", "בעל", "אינו", "נותן"]) ∧
    (pays r ≠ lashed r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SlandererFineCondition
