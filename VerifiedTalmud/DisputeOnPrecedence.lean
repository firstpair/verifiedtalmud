import VerifiedTalmud.Catalog
/-! 41a:7. About what. Precedence. -/
namespace Talmud.DisputeOnPrecedence
open Catalog

def words : List String := ["בשלמא", "למאן", "דאמר", "בשברכותיהן", "שוות", "מחלוקת", "שפיר", "אלא", "למאן", "דאמר", "בשאין", "ברכותיהן", "שוות", "פליגי", "במאי", "פליגי", "א\"ר", "ירמיה", "להקדים"]

abbrev precede4827 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 16).take 2 = ["א\"ר", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 14).take 2 = ["במאי", "פליגי"]) ∧
    (precede4827 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 16).take 3 = ["א\"ר", "ירמיה", "להקדים"]) ∧
    (precede4827 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisputeOnPrecedence
