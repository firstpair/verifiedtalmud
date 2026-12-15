import VerifiedTalmud.Catalog
/-! 5a:1–2. Count only the witnesses and the ox heading. The answer treats the witnesses as outside this criterion under Akiva. The next question proposes splitting the ox category into damage to an ox and injury to a person. It does not settle the classification. -/
namespace Talmud.AkivasAdmissionRuleAndTheCountOfCategories
open Catalog

def paragraph1 : List String := ["עדים", "זוממין", "דממונא", "הוא", "ליתני", "סבר", "לה", "כר\"ע", "דאמר", "אין", "משלמין", "על", "פי", "עצמן"]
def paragraph2 : List String := ["אי", "סבר", "ליה", "כר\"ע", "ליתני", "תרי", "גווני", "שור", "ליתני", "שור", "דאזיק", "שור", "וליתני", "שור", "דאזיק", "אדם"]

def words : List String := paragraph1 ++ paragraph2
abbrev teacher := «rabbi-akiva»
abbrev counted (confession splitOx : Bool) := (if confession then 1 else 0) + (if splitOx then 2 else 1 : Nat)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 7).take 1 = ["כר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 0).take 5 = ["עדים", "זוממין", "דממונא", "הוא", "ליתני"] ∧
     (words.drop 5).take 9 = ["סבר", "לה", "כר\"ע", "דאמר", "אין", "משלמין", "על", "פי", "עצמן"]) ∧
    (teacher = «rabbi-akiva» ∧ counted true false = 2 ∧ counted false false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 18).take 4 = ["ליתני", "תרי", "גווני", "שור"] ∧
     (words.drop 23).take 7 = ["שור", "דאזיק", "שור", "וליתני", "שור", "דאזיק", "אדם"]) ∧
    (counted c true = counted c false + 1) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.AkivasAdmissionRuleAndTheCountOfCategories
