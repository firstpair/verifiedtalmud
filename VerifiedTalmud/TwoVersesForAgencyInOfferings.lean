import VerifiedTalmud.Catalog
/-! 42a:3–4. The first flag marks the second verse, the second that the agent has a share in the offering. A share explains the first verse; the second verse is applied to an agent with no share. An adult acquires a share in the Paschal offering for others, a minor does not; adulthood is modeled as age 13. Rabbi Yitzḥak is left unnamed because several sages share the name. -/
namespace Talmud.TwoVersesForAgencyInOfferings
open Catalog

def paragraph3 : List String := ["אלא", "מהכא", "(שמות", "יב,", "ג)", "ויקחו", "להם", "איש", "שה", "לבית", "אבות", "שה", "לבית", "ודילמא", "התם", "נמי", "דאית", "ליה", "שותפות", "בגוייהו", "א\"כ", "תרי", "קראי", "למה", "לי", "אם", "אינו", "ענין", "להיכא", "דשייך", "תניהו", "ענין", "להיכא", "דלא", "שייך"]
def paragraph4 : List String := ["האי", "מיבעי", "ליה", "לכדרבי", "יצחק", "דא\"ר", "יצחק", "איש", "זוכה", "ולא", "הקטן", "זוכה", "ההוא", "(שמות", "יב,", "ד)", "מאיש", "לפי", "אכלו", "נפקא"]

def words : List String := paragraph3 ++ paragraph4
abbrev agentCase (secondVerse hasShare : Bool) : Bool := hasShare || secondVerse
abbrev canAcquire (age : Nat) : Bool := decide (13 ≤ age)

theorem textualCase (v : Bool) :
    ((words.drop 25).take 10 = ["אם", "אינו", "ענין", "להיכא", "דשייך", "תניהו", "ענין", "להיכא", "דלא", "שייך"]) ∧
    (agentCase true false = true ∧ agentCase false false = false ∧ agentCase v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    ((words.drop 42).take 5 = ["איש", "זוכה", "ולא", "הקטן", "זוכה"]) ∧
    (canAcquire 13 = true ∧ canAcquire 12 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoVersesForAgencyInOfferings
