import VerifiedTalmud.Catalog
/-! 20b:11. Test whether a rental ruling supplies a case of benefit without loss. Soot denotes compensable blackening of the walls. The proof does not decide the general rental question. Keep Rabbi Yehuda’s reported payment obligation fixed. Both potential sources of loss must be absent to use it for this inference. -/
namespace Talmud.JudahBlackenedWalls
open Catalog

def words : List String := ["ת\"ש", "רבי", "יהודה", "אומר", "אף", "זה", "הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר", "ש\"מ", "זה", "נהנה", "וזה", "לא", "חסר", "חייב", "שאני", "התם", "משום", "שחרוריתא", "דאשייתא"]

abbrev supports (benefit otherLoss soot : Bool) := benefit && !(otherLoss || soot)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  false

theorem textualCase (b d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 6 = ["זה", "נהנה", "וזה", "לא", "חסר", "חייב"] ∧
     (words.drop 22).take 5 = ["שאני", "התם", "משום", "שחרוריתא", "דאשייתא"]) ∧
    (supports b d false ≠ supports b d true ↔ b = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> decide

theorem consequence (b d s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 6).take 9 = ["הדר", "בחצר", "חבירו", "שלא", "מדעתו", "צריך", "להעלות", "לו", "שכר"]) ∧
    (supports b d s = true ↔ b = true ∧ d = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases d <;> cases s <;> decide

end Talmud.JudahBlackenedWalls
