import VerifiedTalmud.Catalog
/-! 22b:1. Restrict attention to someone ill. The stated exemption holds precisely in the involuntary case. Compare a blanket exemption for illness with the stated exception, leaving the obligation in force in the other cases by assumption. -/
namespace Talmud.AssiSickExemption
open Catalog

def words : List String := ["בקילעא", "דרב", "אושעיא", "אתו", "ושאלו", "לרב", "אסי", "אמר", "להו", "לא", "שנו", "אלא", "לחולה", "המרגיל", "אבל", "לחולה", "לאונסו", "פטור", "מכלום", "א\"ר", "יוסף", "אצטמיד", "חצביה", "דרב", "נחמן"]

def due (sick involuntary : Bool) := !(sick && involuntary)

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 5).take 2 = ["לרב", "אסי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 20).take 1 = ["יוסף"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 23).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (involuntary : Bool) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 9).take 5 = ["לא", "שנו", "אלא", "לחולה", "המרגיל"] ∧
     (words.drop 14).take 5 = ["אבל", "לחולה", "לאונסו", "פטור", "מכלום"]) ∧
    (due true involuntary = false ↔ involuntary = true) := by
  refine ⟨by decide, ?_⟩
  cases involuntary <;> decide

theorem consequence (sick involuntary : Bool) :
    (inPassage «rav-assi» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 12).take 2 = ["לחולה", "המרגיל"] ∧
     (words.drop 15).take 2 = ["לחולה", "לאונסו"] ∧
     (words.drop 21).take 4 = ["אצטמיד", "חצביה", "דרב", "נחמן"]) ∧
    (due sick involuntary ≠ (!sick) ↔ sick = true ∧ involuntary = false) := by
  refine ⟨by decide, ?_⟩
  cases sick <;> cases involuntary <;> decide

end Talmud.AssiSickExemption
