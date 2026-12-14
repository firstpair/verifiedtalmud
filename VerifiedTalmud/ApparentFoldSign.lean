import VerifiedTalmud.Catalog
/-! 47a:14. The flags record an actual fold and one that appears when she draws her hands back. Shmuel’s explanation widens the wording of Rabbi Yose the Galilean and does not exclude the literal case. -/
namespace Talmud.ApparentFoldSign
open Catalog

def words : List String := ["ואיזהו", "סימנים", "ר'", "יוסי", "הגלילי", "אומר", "משיעלה", "הקמט", "אמר", "שמואל", "לא", "משיעלה", "הקמט", "ממש", "אלא", "כדי", "שתחזיר", "ידיה", "לאחוריה", "ונראית", "כמי", "שיעלה", "הקמט", "תחת", "הדד"]

abbrev sign (actual apparent : Bool) := actual || apparent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 3).take 2 = ["יוסי", "הגלילי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["שמואל"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 9 = ["לא", "משיעלה", "הקמט", "ממש", "אלא", "כדי", "שתחזיר", "ידיה", "לאחוריה"]) ∧
    (sign false a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 2).take 6 = ["ר'", "יוסי", "הגלילי", "אומר", "משיעלה", "הקמט"]) ∧
    (sign true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ApparentFoldSign
