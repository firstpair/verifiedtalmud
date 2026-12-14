import VerifiedTalmud.Catalog
/-! 48b:13–14. The flag records that the father handed her to the husband’s agents. The objection offers entry to the wedding canopy as the excluded case. The model shows any exclusion flag works the same way, which is why the choice needs a proof. -/
namespace Talmud.HandedToHusbandsAgents
open Catalog

def paragraph13 : List String := ["תנא", "מסר", "האב", "לשלוחי", "הבעל", "וזינתה", "הרי", "זו", "בחנק", "מנה\"מ", "א\"ר", "אמי", "בר", "חמא", "אמר", "קרא", "(דברים", "כב,", "כא)", "לזנות", "בית", "אביה", "פרט", "לשמסר", "האב", "לשלוחי", "הבעל"]
def paragraph14 : List String := ["ואימא", "פרט", "שנכנסה", "לחופה", "ולא", "נבעלה"]

def words : List String := paragraph13 ++ paragraph14
abbrev fatherHouse (handedOver : Bool) := !handedOver

theorem textualCase (h : Bool) :
    ((words.drop 19).take 8 = ["לזנות", "בית", "אביה", "פרט", "לשמסר", "האב", "לשלוחי", "הבעל"]) ∧
    (fatherHouse h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 27).take 6 = ["ואימא", "פרט", "שנכנסה", "לחופה", "ולא", "נבעלה"]) ∧
    (fatherHouse a = fatherHouse b ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HandedToHusbandsAgents
