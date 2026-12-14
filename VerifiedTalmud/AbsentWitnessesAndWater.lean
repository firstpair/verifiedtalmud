import VerifiedTalmud.Catalog
/-! 6a:10. A true flag means someone knows of the act, wherever that person is. Rav Amram reports the teaching from Rav Sheshet. The verse is read as requiring that no one know. -/
namespace Talmud.AbsentWitnessesAndWater
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "עמרם", "הא", "מילתא", "אמר", "לן", "רב", "ששת", "ואנהר", "לן", "עיינין", "ממתניתין", "סוטה", "שיש", "לה", "עדים", "במדינת", "הים", "אין", "המים", "בודקין", "אותה", "מ\"ט", "דאמר", "קרא", "(במדבר", "ה,", "יג)", "ונסתרה", "והיא", "נטמאה", "ועד", "אין", "בה", "דליכא", "דידע", "בה", "לאפוקי", "הא", "דהא", "איכא", "דידע", "בה"]

abbrev waterTests (witnessExists : Bool) := !witnessExists

def inPassage (p : Person) : Bool :=
  if p = «rav-amram» then decide ((words.drop 3).take 1 = ["עמרם"]) else
  if p = «rav-sheshet» then decide ((words.drop 9).take 1 = ["ששת"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 14).take 10 = ["סוטה", "שיש", "לה", "עדים", "במדינת", "הים", "אין", "המים", "בודקין", "אותה"]) ∧
    (waterTests true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-amram» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 36).take 3 = ["דליכא", "דידע", "בה"]) ∧
    (waterTests w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.AbsentWitnessesAndWater
