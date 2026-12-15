import VerifiedTalmud.Catalog
/-! 95b:15. The first flag marks a bundle that would rest on the head tefillin, the second that moving them avoids treating them with disgrace. Rav Huna allowed it only to avoid disgrace. The first flag marks that the ruling was given only to avoid disgrace, the second an explicit statement that the place is fit. Rav Huna said nothing about fitness, so no proof follows. -/
namespace Talmud.TefillinTiedOnTheArmNotFitForTwo
open Catalog

def words : List String := ["אימר", "דאמר", "רב", "הונא", "שלא", "ינהג", "בהן", "דרך", "בזיון", "ראוי", "מי", "אמר"]

abbrev mayMoveToArm (burdenOnHead avoidDisgrace : Bool) : Bool := burdenOnHead && avoidDisgrace
abbrev provesTwoOnArm (onlyAvoidDisgrace saidFit : Bool) : Bool := saidFit && !onlyAvoidDisgrace
abbrev ruler : Person := «rav-huna»

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 3 = ["דאמר", "רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 4).take 5 = ["שלא", "ינהג", "בהן", "דרך", "בזיון"]) ∧
    (ruler = «rav-huna» ∧ mayMoveToArm true true = true ∧ mayMoveToArm true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 9).take 3 = ["ראוי", "מי", "אמר"]) ∧
    (provesTwoOnArm true false = false ∧ provesTwoOnArm false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TefillinTiedOnTheArmNotFitForTwo
