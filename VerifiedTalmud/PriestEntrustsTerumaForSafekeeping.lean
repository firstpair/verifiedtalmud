import VerifiedTalmud.Catalog
/-! 30b:26. The priest entrusts teruma to a custodian. Preserving its purity earns approval. The model concerns the parable alone. He threatens to burn it in the custodian’s presence exactly if the custodian fails to keep it pure. -/
namespace Talmud.PriestEntrustsTerumaForSafekeeping
open Catalog

def words : List String := ["תנא", "דבי", "ר'", "ישמעאל", "משל", "לכהן", "שמסר", "תרומה", "לעם", "הארץ", "ואמר", "לו", "אם", "אתה", "משמרה", "בטהרה", "מוטב", "ואם", "לאו", "הריני", "שורפה", "לפניך"]

abbrev response (keptPure : Bool) := if keptPure then "approval" else "burn before custodian"

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 6 = ["משל", "לכהן", "שמסר", "תרומה", "לעם", "הארץ"] ∧
     (words.drop 12).take 5 = ["אם", "אתה", "משמרה", "בטהרה", "מוטב"]) ∧
    (response true = "approval") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 17).take 5 = ["ואם", "לאו", "הריני", "שורפה", "לפניך"]) ∧
    (response k = "burn before custodian" ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PriestEntrustsTerumaForSafekeeping
