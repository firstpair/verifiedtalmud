import VerifiedTalmud.Catalog
/-! 66a:17. Code 1 stands for singeing in the fire on the stalk, code 2 for beating it with reeds and stalks, code 0 for nothing before harvest. The Rabbis beat it with reeds and stalks so the kernels are not crushed; before harvest there is nothing to do. -/
namespace Talmud.SingeingOrBeatingTheOmer
open Catalog

def words : List String := ["מתני׳", "קצרוהו", "ונתנוהו", "בקופות", "הביאוהו", "לעזרה", "והיו", "מהבהבין", "אותו", "באור", "כדי", "לקיים", "בו", "מצות", "קלי", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "בקנים", "ובקולחות", "חובטין", "אותו", "כדי", "שלא", "יתמעך"]

abbrev method (meirView harvested : Bool) : Nat := if !harvested then 0 else if meirView then 1 else 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 16).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 6).take 4 = ["והיו", "מהבהבין", "אותו", "באור"]) ∧
    (method true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 20).take 4 = ["בקנים", "ובקולחות", "חובטין", "אותו"]) ∧
    (method false true = 2 ∧ method v false = 0) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.SingeingOrBeatingTheOmer
