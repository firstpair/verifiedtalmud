import VerifiedTalmud.Catalog
/-! 14a:10–11. First flag: the courtyard is designated for both partners’ produce; second: also for their oxen. Exempt only when designated for both; Rav Yosef’s baraita speaks of one designated for produce but not oxen, so it is the injured party’s courtyard for Eating. First flag: the courtyard is compared to an inn; second: it is compared to a valley. Rav Yosef’s baraita likens it to an inn, where oxen are not usually brought, so the owner is liable; the other likens it to a valley, where he is exempt. -/
namespace Talmud.RavYosefsCourtyardForProduceOnly
open Catalog

def paragraph10 : List String := ["כי", "תניא", "ההיא", "בחצר", "מיוחדת", "לזה", "ולזה", "בין", "לפירות", "בין", "לשוורים", "ההיא", "דרב", "יוסף", "בחצר", "מיוחדת", "לפירות", "ואינה", "מיוחדת", "לשוורים", "דלגבי", "שן", "הויא", "לה", "חצר", "הניזק"]
def paragraph11 : List String := ["דיקא", "נמי", "דקתני", "הכא", "דומיא", "דפונדק", "וקתני", "התם", "דומיא", "דבקעה", "שמע", "מינה"]

def words : List String := paragraph10 ++ paragraph11
abbrev exemptForEating (forProduce forOxen : Bool) : Bool := forProduce && forOxen
abbrev ownerLiable (innLike valleyLike : Bool) : Bool := innLike && !valleyLike

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 2 = ["דרב", "יוסף"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 14).take 6 = ["בחצר", "מיוחדת", "לפירות", "ואינה", "מיוחדת", "לשוורים"]) ∧
    (exemptForEating true true = true ∧ exemptForEating true false = false ∧ exemptForEating false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (i : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 28).take 4 = ["דקתני", "הכא", "דומיא", "דפונדק"]) ∧
    (ownerLiable true false = true ∧ ownerLiable i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.RavYosefsCourtyardForProduceOnly
