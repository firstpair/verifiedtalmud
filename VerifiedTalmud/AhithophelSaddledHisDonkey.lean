import VerifiedTalmud.Catalog
/-! 11a:20. The flags mark counsel that was taken and his going home. He saddled his donkey, went home and strangled himself. The flags mark a conditional curse and one spoken by a sage. David’s curse was conditional, yet it came to pass: the curse of a sage takes effect even on a condition. -/
namespace Talmud.AhithophelSaddledHisDonkey
open Catalog

def words : List String := ["ואפ\"ה", "כתיב", "(שמואל", "ב", "יז,", "כג)", "ואחיתופל", "ראה", "כי", "לא", "נעשתה", "עצתו", "ויחבוש", "את", "החמור", "ויקם", "וילך", "אל", "ביתו", "(ו)", "אל", "עירו", "ויצו", "אל", "ביתו", "ויחנק", "וגו'"]

abbrev strangled (counselTaken wentHome : Bool) := !counselTaken && wentHome
abbrev curseTakesEffect (conditional fromSage : Bool) := fromSage || !conditional

def inPassage (p : Person) : Bool :=
  if p = «achitofel» then decide ((words.drop 6).take 1 = ["ואחיתופל"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «achitofel» = true ∧
     (words.drop 6).take 6 = ["ואחיתופל", "ראה", "כי", "לא", "נעשתה", "עצתו"]) ∧
    (strangled false true = true ∧ strangled true h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «achitofel» = true ∧
     (words.drop 15).take 4 = ["ויקם", "וילך", "אל", "ביתו"]) ∧
    (curseTakesEffect true true = true ∧ curseTakesEffect false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.AhithophelSaddledHisDonkey
