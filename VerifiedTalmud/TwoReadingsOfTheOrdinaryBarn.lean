import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 11a:9. Rav Kahana responds to Rav Yehuda at 11a:7–9. Treat ordinary use and adornment as separate possible grounds. An independently sufficient ground masks disagreement. Compare two authorities who share a rule for adornment and differ on the ordinary storehouse. Test the cases separately. -/
namespace Talmud.TwoReadingsOfTheOrdinaryBarn
open Catalog

def words : List String := ["אלא", "מאי", "אית", "לך", "למימר", "מתקשטות", "תנאי", "היא", "לדידי", "נמי", "סתמא", "תנאי", "היא", "דתניא", "ביתך", "ביתך", "המיוחד", "לך", "פרט", "לבית", "התבן", "ולבית", "הבקר", "ולבית", "העצים", "ולבית", "האוצרות", "שפטורין", "מן", "המזוזה", "ויש", "מחייבין"]

def context11ap7 : List String := ["תני", "רב", "כהנא", "קמיה", "דרב", "יהודה", "בית", "התבן", "ובית", "הבקר", "ובית", "העצים", "ובית", "האוצרות", "פטורים", "מן", "המזוזה", "מפני", "שהנשים", "נאותות", "בהן", "ומאי", "נאותות", "רוחצות", "א\"ל", "רב", "יהודה", "טעמא", "דרוחצות", "הא", "סתמא", "חייבין", "והתניא", "רפת", "בקר", "פטורה", "מן", "המזוזה"]
abbrev duty2029 (ordinary adorn ordinaryRule adornRule : Bool) := (ordinary && ordinaryRule) || (adorn && adornRule)
def inPassage (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((context11ap7.drop 1).take 2 = ["רב", "כהנא"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context11ap7.drop 4).take 2 = ["דרב", "יהודה"]) else
  false

theorem textualCase (o a r : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 8 = ["מתקשטות", "תנאי", "היא", "לדידי", "נמי", "סתמא", "תנאי", "היא"]) ∧
    (duty2029 o a true r ≠ duty2029 o a false r ↔ o = true ∧ (a = false ∨ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> cases r <;> decide

theorem consequence (x y a : Bool) :
    (inPassage «rav-kahana-unspecified-bavli» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 18).take 14 = ["פרט", "לבית", "התבן", "ולבית", "הבקר", "ולבית", "העצים", "ולבית", "האוצרות", "שפטורין", "מן", "המזוזה", "ויש", "מחייבין"]) ∧
    ((duty2029 false true x a = duty2029 false true y a ∧ duty2029 true false x a ≠ duty2029 true false y a) ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases x <;> cases y <;> cases a <;> decide

end Talmud.TwoReadingsOfTheOrdinaryBarn
