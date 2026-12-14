import VerifiedTalmud.Catalog
/-! 133b:18. Rava taught the bandage cure in Meḥoza, and told the doctor’s sons he had left them one cure unrevealed. The doctor Manyomei has no catalog entry and is left unnamed. One who washes his face and does not dry it well develops scabs. The first flag marks washing, the second drying well. -/
namespace Talmud.WashedAndUndriedFace
open Catalog

def words : List String := ["דרשה", "רבא", "במחוזא", "קרעינהו", "בני", "מניומי", "אסיא", "למנייהו", "אמר", "להו", "שבקי", "לכו", "חדא", "דאמר", "שמואל", "האי", "מאן", "דמשי", "אפיה", "ולא", "נגיב", "טובא", "נקטרו", "ליה"]

abbrev kept (cures : Nat) : Nat := 1
abbrev revealed (cures : Nat) : Nat := cures - kept cures
abbrev scabs (washed dried : Bool) : Bool := washed && !dried

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["דרשה", "רבא", "במחוזא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 13).take 2 = ["דאמר", "שמואל"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 10).take 3 = ["שבקי", "לכו", "חדא"]) ∧
    (revealed (n + 1) = n) := by
  refine ⟨by decide, ?_⟩
  unfold revealed kept
  omega

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 15).take 9 = ["האי", "מאן", "דמשי", "אפיה", "ולא", "נגיב", "טובא", "נקטרו", "ליה"]) ∧
    (scabs true false = true ∧ scabs true true = false ∧ scabs false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WashedAndUndriedFace
