import VerifiedTalmud.Catalog
/-! 108b:14. The first flag marks a claim whose wording includes the jugs, the second admitting the jugs. On Admon’s reading the claim of “jugs of oil” includes the jugs, so the admission is partial and the oath rolls over onto the oil. For the Rabbis the claim was oil alone, so what he admitted was not claimed. -/
namespace Talmud.JugsOfOilAndAdmonsRollOver
open Catalog

def words : List String := ["אדמון", "אומר", "יש", "בלשון", "הזה", "לשון", "קנקנים", "ומגו", "דקמשתבע", "אקנקנים", "משתבע", "נמי", "אשמן", "על", "ידי", "גלגול", "ורבנן", "סברי", "אין", "בלשון", "הזה", "לשון", "קנקנים", "מה", "שטענו", "לא", "הודה", "לו", "ומה", "שהודה", "לו", "לא", "טענו:"]

abbrev partialAdmission (claimIncludesJugs admittedJugs : Bool) : Bool := claimIncludesJugs && admittedJugs

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 0).take 2 = ["אדמון", "אומר"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «admon» = true ∧
     (words.drop 2).take 5 = ["יש", "בלשון", "הזה", "לשון", "קנקנים"]) ∧
    (partialAdmission true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «admon» = true ∧
     (words.drop 23).take 8 = ["מה", "שטענו", "לא", "הודה", "לו", "ומה", "שהודה", "לו"]) ∧
    (partialAdmission false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.JugsOfOilAndAdmonsRollOver
