import VerifiedTalmud.Catalog
/-! 103b:7. The first flag is Rabbi Elazar’s view, the second that the limb from a living animal was divided outside the mouth. He is liable even then. Since the passage sets him against Rabbi Yoḥanan and Reish Lakish, this is the Amora Rabbi Elazar ben Pedat. Lacking only the bringing together is not like lacking an action. On the other view, dividing it outside exempts. -/
namespace Talmud.DividingALimbBeforeEating
open Catalog

def words : List String := ["ורבי", "אלעזר", "אמר", "אפילו", "חלקו", "מבחוץ", "נמי", "חייב", "מחוסר", "קריבה", "לאו", "כמחוסר", "מעשה", "דמי"]

abbrev liableForLimb (elazarView dividedOutside : Bool) : Bool := !dividedOutside || elazarView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["ורבי", "אלעזר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 5 = ["אפילו", "חלקו", "מבחוץ", "נמי", "חייב"]) ∧
    (liableForLimb true d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 6 = ["מחוסר", "קריבה", "לאו", "כמחוסר", "מעשה", "דמי"]) ∧
    (liableForLimb false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DividingALimbBeforeEating
