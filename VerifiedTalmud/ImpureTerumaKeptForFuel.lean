import VerifiedTalmud.Catalog
/-! 33b:7. A decree lest it lead to a stumbling block, eating it by mistake. The flags mark impure teruma and a risk of stumbling. The bread is thrown among the firewood and the oil is put in a repulsive vessel, so there is no risk and the use is permitted. -/
namespace Talmud.ImpureTerumaKeptForFuel
open Catalog

def words : List String := ["אמר", "רבא", "גזירה", "דילמא", "אתי", "בהו", "לידי", "תקלה", "אמר", "ליה", "אביי", "ומי", "חיישינן", "לתקלה", "והא", "תניא", "מדליקין", "בפת", "ובשמן", "של", "תרומה", "שנטמאת", "אמר", "ליה", "פת", "זריק", "ליה", "בין", "העצים", "שמן", "של", "תרומה", "רמי", "ליה", "בכלי", "מאוס"]

abbrev permittedUse (impureTeruma stumblingRisk : Bool) : Bool := !stumblingRisk
abbrev risk (keptRepulsively : Bool) : Bool := !keptRepulsively

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 10).take 1 = ["אביי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 2).take 6 = ["גזירה", "דילמא", "אתי", "בהו", "לידי", "תקלה"]) ∧
    (permittedUse t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 24).take 5 = ["פת", "זריק", "ליה", "בין", "העצים"]) ∧
    (permittedUse t (risk true) = true ∧ permittedUse t (risk false) = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ImpureTerumaKeptForFuel
