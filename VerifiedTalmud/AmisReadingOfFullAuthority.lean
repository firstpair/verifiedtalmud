import VerifiedTalmud.Catalog
/-! 75a:1–2. Encode performance of levirate betrothal by true. Mention of both cases alone does not select the case of full authority. Assume with this argument that the language of completion requires levirate betrothal. No general sufficiency for annulment is inferred. -/
namespace Talmud.AmisReadingOfFullAuthority
open Catalog

def paragraph1 : List String := ["תניא", "כוותיה", "דר'", "אמי", "דקתני", "בין", "שעשה", "בה", "מאמר", "ובין", "שלא", "עשה", "בה", "מאמר"]
def paragraph2 : List String := ["א\"נ", "מרישא", "דקתני", "משנכנסה", "לרשותו", "נגמרה", "לו", "ואי", "דלא", "קדיש", "מאי", "נגמרה", "לו", "תפשוט", "מיניה", "כשעשה", "בה", "מאמר"]

def words : List String := paragraph1 ++ paragraph2
abbrev casesMentioned := [true,false]
abbrev explainsFull (maamar : Bool) := maamar ∈ casesMentioned ∧ maamar = true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 2).take 2 = ["דר'", "אמי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 0).take 14 = ["תניא", "כוותיה", "דר'", "אמי", "דקתני", "בין", "שעשה", "בה", "מאמר", "ובין", "שלא", "עשה", "בה", "מאמר"]) ∧
    (true ∈ casesMentioned ∧ false ∈ casesMentioned) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     (words.drop 17).take 4 = ["משנכנסה", "לרשותו", "נגמרה", "לו"] ∧
     (words.drop 21).take 11 = ["ואי", "דלא", "קדיש", "מאי", "נגמרה", "לו", "תפשוט", "מיניה", "כשעשה", "בה", "מאמר"]) ∧
    (explainsFull m ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AmisReadingOfFullAuthority
