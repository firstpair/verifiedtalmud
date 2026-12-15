import VerifiedTalmud.Catalog
/-! 40b:10. Produce from his own hand is forbidden, but what comes from the storehouse is permitted. The first flag is that the priest is suspected; the second that the produce comes from the storehouse. He is afraid that the Sages will hear and ruin him, so he does not mix teruma into his store. The first flag is that the produce comes from the store; the second that he risks exposure there. -/
namespace Talmud.TerumaFromTheStorehouse
open Catalog

def words : List String := ["וכן", "לתרומה:", "מאי", "וכן", "לתרומה", "אמר", "רב", "ששת", "וכן", "לכהן", "החשוד", "למכור", "תרומה", "לשם", "חולין", "לפניו", "הוא", "דאסור", "אבל", "הבא", "מן", "האוצר", "ומן", "ההפתק", "ומן", "הסלולה", "מותר", "אירתותי", "מירתת", "סבר", "שמעי", "ביה", "רבנן", "ומפסדו", "לי'", "מינאי:"]

abbrev permitted (suspect fromStore : Bool) : Bool := !suspect || fromStore
abbrev deterred (fromStore exposureRisk : Bool) : Bool := fromStore && exposureRisk

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet» then decide ((words.drop 6).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 15).take 3 = ["לפניו", "הוא", "דאסור"]) ∧
    (permitted s true = true ∧ permitted true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-sheshet» = true ∧
     (words.drop 27).take 2 = ["אירתותי", "מירתת"]) ∧
    (deterred true true = true ∧ deterred false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TerumaFromTheStorehouse
