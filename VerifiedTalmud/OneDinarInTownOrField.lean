import VerifiedTalmud.Catalog
/-! 11a:8. The beam proverb illustrates Rava’s answer to Abaye about retrieving a carcass. With both values within the loss, equal balances characterize equal values even if access changes. Contrast the earlier hypothetical with the one-dinar example. Under the same loss, a three-dinar gain in salvage would reduce the balance by three, providing a separate incentive to retrieve it. -/
namespace Talmud.OneDinarInTownOrField
open Catalog

def words : List String := ["ומי", "איכא", "כה\"ג", "אין", "דהא", "אמרי", "אינשי", "כשורא", "במתא", "בזוזא", "כשורא", "בדברא", "בזוזא"]

def context11ap5 : List String := ["אמר", "ליה", "אביי", "לרבא", "האי", "טורח", "נבילה", "ה\"ד"]
def context11ap6 : List String := ["אילימא", "דבבירא", "שויא", "זוזא", "ואגודא", "שויא", "ארבע", "כי", "טרח", "בדנפשיה", "טרח"]
def context11ap7 : List String := ["א\"ל", "לא", "צריכא", "דבבירא", "שויא", "זוזא", "ואגודא", "נמי", "שויא", "זוזא"]
def balance (loss salvage : Nat) := loss - salvage
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context11ap5.drop 2).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context11ap5.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (x y d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 6 = ["כשורא", "במתא", "בזוזא", "כשורא", "בדברא", "בזוזא"]) ∧
    (((context11ap7.drop 3).take 7 = ["דבבירא", "שויא", "זוזא", "ואגודא", "נמי", "שויא", "זוזא"]) ∧ (x ≤ d → y ≤ d → (balance d x = balance d y ↔ x = y))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold balance
  omega

theorem consequence (d : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 3 = ["ומי", "איכא", "כה\"ג"] ∧
     (words.drop 7).take 6 = ["כשורא", "במתא", "בזוזא", "כשורא", "בדברא", "בזוזא"]) ∧
    (((context11ap6.drop 1).take 6 = ["דבבירא", "שויא", "זוזא", "ואגודא", "שויא", "ארבע"]) ∧ (4 ≤ d → balance d 1 = balance d 4 + 3 ∧ balance d 1 ≠ balance d 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold balance
  omega

end Talmud.OneDinarInTownOrField
