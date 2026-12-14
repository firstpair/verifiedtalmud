import VerifiedTalmud.Catalog
/-! 24b:4. The flags mark cooked fat and fat into which some oil was mixed. The difference between the Rabbis and the first tanna is Rav Beruna’s ruling in Rav’s name about cooked fat mixed with oil; elsewhere they agree. The Gemara does not say which side permits the mixture (ולא מסיימי), so the model records only where the views part, not which view permits. Without oil the two agree. -/
namespace Talmud.CookedFatMixedWithOil
open Catalog

def words : List String := ["ולא", "באליה", "כו':", "חכמים", "היינו", "תנא", "קמא", "איכא", "בינייהו", "דרב", "ברונא", "אמר", "רב", "ולא", "מסיימי:"]

abbrev viewsDiffer (cooked mixedWithOil : Bool) : Bool := cooked && mixedWithOil

def inPassage (p : Person) : Bool :=
  if p = «rav-berona» then decide ((words.drop 9).take 4 = ["דרב", "ברונא", "אמר", "רב"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["ברונא", "אמר", "רב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 7).take 6 = ["איכא", "בינייהו", "דרב", "ברונא", "אמר", "רב"]) ∧
    (viewsDiffer true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-berona» = true ∧
     inPassage «rav» = true ∧
     (words.drop 13).take 2 = ["ולא", "מסיימי:"]) ∧
    (viewsDiffer c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CookedFatMixedWithOil
