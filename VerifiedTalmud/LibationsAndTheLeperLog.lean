import VerifiedTalmud.Catalog
/-! 44b:3. Kind 1 is the leper’s log of oil, kind 2 libations. Abaye keeps the text: both, when they come with the offering, are permitted by its blood and so subject to piggul. Brought on their own, neither is permitted by an offering’s blood, so neither is subject to piggul. -/
namespace Talmud.LibationsAndTheLeperLog
open Catalog

def words : List String := ["אלא", "א\"ר", "ירמיה", "לעולם", "ר\"מ", "היא", "וסמי", "מיכן", "נסכים", "אמר", "אביי", "לעולם", "לא", "תסמי", "ותנא", "לוג", "הבא", "עם", "האשם", "והוא", "הדין", "לנסכים", "הבאין", "עם", "הזבח", "והדר", "תנא", "נסכים", "הבאין", "בפני", "עצמן", "והוא", "הדין", "ללוג", "הבא", "בפני", "עצמו:"]

abbrev permittedByBlood (comesWithOffering : Bool) (kind : Nat) : Bool := comesWithOffering && (kind == 1 || kind == 2)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 3 = ["א\"ר", "ירמיה", "לעולם"]) else
  if p = «abaye» then decide ((words.drop 9).take 3 = ["אמר", "אביי", "לעולם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 14).take 11 = ["ותנא", "לוג", "הבא", "עם", "האשם", "והוא", "הדין", "לנסכים", "הבאין", "עם", "הזבח"]) ∧
    (permittedByBlood true 1 = true ∧ permittedByBlood true 2 = true ∧ permittedByBlood true 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k : Nat) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 25).take 6 = ["והדר", "תנא", "נסכים", "הבאין", "בפני", "עצמן"]) ∧
    (permittedByBlood false k = false) := by
  refine ⟨by decide, ?_⟩
  simp [permittedByBlood]

end Talmud.LibationsAndTheLeperLog
