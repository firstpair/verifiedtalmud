import VerifiedTalmud.Catalog
/-! 21b:13. The first flag marks that the sukka has permanence, the second that its roofing rests on something susceptible to impurity; roofing atop the bed rests on its own poles and moves with the bed, so it has permanence. With permanence given (first flag true), fitness depends on the second flag; the roofing is not supported by the bed, which is susceptible to impurity, so the sukka is fit. -/
namespace Talmud.RoofingAtopTheBed
open Catalog

def words : List String := ["אמר", "אביי", "לא", "שנו", "אלא", "סמך", "אבל", "סיכך", "על", "גב", "המטה", "כשרה", "מאי", "טעמא", "למאן", "דאמר", "לפי", "שאין", "לה", "קבע", "הרי", "יש", "לה", "קבע", "למאן", "דאמר", "מפני", "שמעמידה", "בדבר", "המקבל", "טומאה", "הרי", "אין", "מעמידה", "בדבר", "המקבל", "טומאה:"]

abbrev fitAbaye (hasPermanence supportedBySusceptible : Bool) := hasPermanence && !supportedBySusceptible

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 10 = ["למאן", "דאמר", "לפי", "שאין", "לה", "קבע", "הרי", "יש", "לה", "קבע"]) ∧
    (fitAbaye p false = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 31).take 5 = ["הרי", "אין", "מעמידה", "בדבר", "המקבל"]) ∧
    (fitAbaye true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RoofingAtopTheBed
