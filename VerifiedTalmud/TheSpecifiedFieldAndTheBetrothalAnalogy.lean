import VerifiedTalmud.Catalog
/-! 16b:7. Take Rabbi Meir’s reported ruling on betrothal as given. The bridge transfers effectiveness to the sale of a specific field under the conditions being discussed. A positive betrothal ruling can coexist logically with a failed sale only if the proposed implication fails. -/
namespace Talmud.TheSpecifiedFieldAndTheBetrothalAnalogy
open Catalog

def words : List String := ["והא", "אשה", "כשדה", "זו", "דמיא", "וא\"ר", "מאיר", "מקודשת:"]

abbrev bridge76 (betrothed sale : Bool) := betrothed = true → sale = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 6).take 1 = ["מאיר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 8 = ["והא", "אשה", "כשדה", "זו", "דמיא", "וא\"ר", "מאיר", "מקודשת:"]) ∧
    (bridge76 true s → s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 3 = ["כשדה", "זו", "דמיא"] ∧
     (words.drop 6).take 2 = ["מאיר", "מקודשת:"]) ∧
    (¬ bridge76 true false ∧ bridge76 true true ∧ bridge76 false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheSpecifiedFieldAndTheBetrothalAnalogy
