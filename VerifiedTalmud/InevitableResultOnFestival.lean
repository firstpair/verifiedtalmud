import VerifiedTalmud.Catalog
/-! 111b:1. The flags mark inserting it tightly and a Festival day. Rabbi Shimon, abbreviated in the text, exempts an unintended act. He concedes when the forbidden result is inevitable. -/
namespace Talmud.InevitableResultOnFestival
open Catalog

def words : List String := ["אסור", "להדוקיה", "ביומא", "טבא", "בההיא", "אפילו", "ר\"ש", "מודה", "דאביי", "ורבא", "דאמרי", "תרווייהו", "מודה", "ר\"ש", "בפסיק", "רישיה", "ולא", "ימות"]

abbrev mayInsert (tightly festival : Bool) := !(tightly && festival)
abbrev exempt (unintended inevitable : Bool) := unintended && !inevitable

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 2 = ["דאביי", "ורבא"]) else
  if p = «rava» then decide ((words.drop 9).take 2 = ["ורבא", "דאמרי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["אסור", "להדוקיה", "ביומא", "טבא"]) ∧
    (mayInsert t true = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (i : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["בפסיק", "רישיה", "ולא", "ימות"]) ∧
    (exempt true i = true ↔ i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.InevitableResultOnFestival
