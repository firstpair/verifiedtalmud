import VerifiedTalmud.Catalog
/-! 12a:14. Record the vessel as the paragraph states it. The paragraph links the vessel to whether the kingship endured. -/
namespace Talmud.HornAndFlaskKings
open Catalog

def words : List String := ["(שמואל", "א", "ב,", "א)", "רמה", "קרני", "באלהי", "רמה", "קרני", "ולא", "רמה", "פכי", "דוד", "ושלמה", "שנמשחו", "בקרן", "נמשכה", "מלכותן", "שאול", "ויהוא", "שנמשחו", "בפך", "לא", "נמשכה", "מלכותן:"]

abbrev withHorn (p : Person) : Option Bool := if p = «king-david» ∨ p = «king-solomon» then some true else if p = «king-saul» ∨ p = «yehu» then some false else none

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 12).take 1 = ["דוד"]) else
  if p = «king-solomon» then decide ((words.drop 13).take 1 = ["ושלמה"]) else
  if p = «king-saul» then decide ((words.drop 18).take 1 = ["שאול"]) else
  if p = «yehu» then decide ((words.drop 19).take 1 = ["ויהוא"]) else
  false

theorem textualCase  :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «yehu» = true ∧
     (words.drop 12).take 6 = ["דוד", "ושלמה", "שנמשחו", "בקרן", "נמשכה", "מלכותן"]) ∧
    (withHorn «king-david» = some true ∧ withHorn «king-solomon» = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «king-david» = true ∧
     inPassage «king-solomon» = true ∧
     inPassage «king-saul» = true ∧
     inPassage «yehu» = true ∧
     (words.drop 18).take 7 = ["שאול", "ויהוא", "שנמשחו", "בפך", "לא", "נמשכה", "מלכותן:"]) ∧
    (withHorn «king-saul» = some false ∧ withHorn «yehu» = some false ∧ withHorn «king-david» ≠ withHorn «king-saul») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HornAndFlaskKings
