import VerifiedTalmud.Catalog
/-! 82b:10. The preceding account identifies Shevilnai as the name of Cozbi daughter of Zur. The index follows that narrative identification. The setting changes but the name persists. The final phrase extends the reproach to the mother in the reported rhetoric. -/
namespace Talmud.ShevilnaiInTwoSayings
open Catalog

def words : List String := ["והיינו", "דאמרי", "אינשי", "בין", "קני", "לאורבני", "שוילנאי", "מאי", "בעיא", "בהדי", "קלפי", "דקני", "שוילנאי", "מאי", "בעיא", "גפתה", "לאמה"]

abbrev sayings462 (second : Bool) := (if second then "reed peelings" else "reeds and willows","Shevilnai")

def inPassage (p : Person) : Bool :=
  if p = «cozbi» then decide ((words.drop 6).take 1 = ["שוילנאי"]) else
  false

theorem textualCase  :
    (inPassage «cozbi» = true ∧
     (words.drop 3).take 6 = ["בין", "קני", "לאורבני", "שוילנאי", "מאי", "בעיא"]) ∧
    (sayings462 false = ("reeds and willows","Shevilnai")) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «cozbi» = true ∧
     (words.drop 9).take 6 = ["בהדי", "קלפי", "דקני", "שוילנאי", "מאי", "בעיא"] ∧
     (words.drop 15).take 2 = ["גפתה", "לאמה"]) ∧
    ((sayings462 true).1 ≠ (sayings462 false).1 ∧ (sayings462 true).2 = (sayings462 false).2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShevilnaiInTwoSayings
