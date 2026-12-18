import VerifiedTalmud.Catalog
import VerifiedTalmud.AgentPremium
/-! 98a:14–15. For the two examples charge the larger of the value taken and the proceeds against a settlement of two hundred. Compare the widow’s suggested alternative. Read Rav Naḥman’s report from Rabba bar Avuh with 98b:1. Apply the nonfixed-price branch in Rav Pappa’s later formulation to the hundred-dinar excess. -/
namespace Talmud.TheWidowsProfitAndTheOwnerOfTheMoney
open Catalog

def paragraph14 : List String := ["גמ׳", "מאי", "שנא", "שוה", "מאתים", "במנה", "דאמרי", "לה", "את", "אפסדת", "שוה", "מנה", "במאתים", "נמי", "תימא", "אנא", "ארווחנא"]
def paragraph15 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה"]

def words : List String := paragraph14 ++ paragraph15
abbrev remaining1358 (value proceeds : Nat) := 200 - max value proceeds
abbrev ownerRule1358 := Talmud.AgentPremium.premium «rav-pappa» False

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 18).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 21).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 3).take 3 = ["שוה", "מאתים", "במנה"] ∧
     (words.drop 10).take 7 = ["שוה", "מנה", "במאתים", "נמי", "תימא", "אנא", "ארווחנא"]) ∧
    (remaining1358 200 100 = 0 ∧ remaining1358 100 200 = 0 ∧ 200 - 100 = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (agent owner : Nat) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 17).take 7 = ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה"]) ∧
    (ownerRule1358 100 agent owner → agent = 0 ∧ owner = 100) := by
  refine ⟨by decide, ?_⟩
  simp [ownerRule1358, Talmud.AgentPremium.premium] <;> omega

end Talmud.TheWidowsProfitAndTheOwnerOfTheMoney
