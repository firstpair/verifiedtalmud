import VerifiedTalmud.Catalog
/-! 25a:2. Rav Adda’s proposed inference addressed to Rava, before the scriptural reply. Susceptibility through the airspace is the comparison axis. -/
namespace Talmud.EarthenwareInference
open Catalog

def words : List String := ["א\"ל", "רב", "אדא", "בר", "אהבה", "לרבא", "ויהא", "כלי", "חרס", "מיטמא", "מגבו", "מק\"ו", "ומה", "כל", "הכלים", "שאין", "מיטמאין", "מאוירן", "מיטמאין", "מגבן", "כלי", "חרס", "שמיטמא", "מאוירו", "אינו", "דין", "שיטמא", "מגבו"]

def monotone (exterior : Bool → Prop) := exterior false → exterior true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  false

theorem proposal (exterior : Bool → Prop) (h : monotone exterior) (ordinary : exterior false) :
    (inPassage «rava» = true ∧
     (words.drop 13).take 7 = ["כל", "הכלים", "שאין", "מיטמאין", "מאוירן", "מיטמאין", "מגבן"] ∧
     (words.drop 20).take 8 = ["כלי", "חרס", "שמיטמא", "מאוירו", "אינו", "דין", "שיטמא", "מגבו"]) ∧
    (exterior true) := by
  refine ⟨by decide, ?_⟩
  exact h ordinary

theorem countermodel  :
    (inPassage «rava» = true ∧
     (words.drop 6).take 6 = ["ויהא", "כלי", "חרס", "מיטמא", "מגבו", "מק\"ו"]) ∧
    (∃ e : Bool → Prop, e false ∧ ¬ e true) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun x => x = false, rfl, by decide⟩

end Talmud.EarthenwareInference
