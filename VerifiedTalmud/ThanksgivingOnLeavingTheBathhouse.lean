import VerifiedTalmud.Catalog
/-! 60a:26. The earlier entry prayer asks for protection. On emerging the speaker gives thanks. The completed action belongs to the exit formula in this pair of prayers. -/
namespace Talmud.ThanksgivingOnLeavingTheBathhouse
open Catalog

def words : List String := ["כי", "נפיק", "מאי", "אומר", "א\"ר", "אחא", "מודה", "אני", "לפניך", "יי'", "אלהי", "שהצלתני", "מן", "האור"]

abbrev speech339 (exited : Bool) := if exited then ("thanks","past") else ("petition","future")

def inPassage (p : Person) : Bool :=
  if p = «rav-aha» then decide ((words.drop 4).take 2 = ["א\"ר", "אחא"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha» = true ∧
     (words.drop 0).take 4 = ["כי", "נפיק", "מאי", "אומר"] ∧
     (words.drop 4).take 5 = ["א\"ר", "אחא", "מודה", "אני", "לפניך"]) ∧
    ((speech339 true).1 = "thanks" ∧ (speech339 false).1 = "petition") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rav-aha» = true ∧
     (words.drop 11).take 3 = ["שהצלתני", "מן", "האור"]) ∧
    ((speech339 e).2 = "past" ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThanksgivingOnLeavingTheBathhouse
