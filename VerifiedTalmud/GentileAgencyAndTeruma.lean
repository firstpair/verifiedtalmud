import VerifiedTalmud.Catalog
/-! 71b:9–11. The flags record whether the agent is of the covenant and whether the agency in question is derived from teruma. Rav Ashi limits the exclusion of gentiles to teruma, so elsewhere even a gentile would be an agent. The same definition. All agency in the Torah is derived from teruma, so the condition “children of the covenant” applies everywhere and a gentile agent is never valid. -/
namespace Talmud.GentileAgencyAndTeruma
open Catalog

def paragraph9 : List String := ["רב", "אשי", "אמר", "כי", "אמרינן", "אין", "שליחות", "לנכרי", "הני", "מילי", "בתרומה", "אבל", "בכל", "התורה", "כולה", "יש", "שליחות", "לנכרי"]
def paragraph10 : List String := ["והא", "דרב", "אשי", "ברותא", "היא", "מאי", "שנא", "תרומה", "דלא", "דכתיב", "(במדבר", "יח,", "כח)", "אתם", "גם", "אתם", "מה", "אתם", "בני", "ברית", "אף", "שלוחכם", "נמי", "בני", "ברית"]
def paragraph11 : List String := ["שליחות", "דכל", "התורה", "כולה", "נמי", "מתרומה", "גמרינן", "לה", "אלא", "דרב", "אשי", "ברותא", "היא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev agencyValid (agentInCovenant derivedFromTeruma : Bool) := agentInCovenant || !derivedFromTeruma

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 10).take 8 = ["בתרומה", "אבל", "בכל", "התורה", "כולה", "יש", "שליחות", "לנכרי"]) ∧
    (agencyValid c false = true ∧ agencyValid c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 43).take 8 = ["שליחות", "דכל", "התורה", "כולה", "נמי", "מתרומה", "גמרינן", "לה"]) ∧
    ((∀ t : Bool, agencyValid c t = true) ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GentileAgencyAndTeruma
