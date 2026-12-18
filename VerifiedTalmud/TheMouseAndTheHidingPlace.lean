import VerifiedTalmud.Catalog
/-! 56b:1–2. Formalize the rejoinder by requiring both buyer and seller. Compare the effect of removing each from a candidate exchange. Separate the role of holding the money from participation. The model concerns whether recovery from the seller is available. -/
namespace Talmud.TheMouseAndTheHidingPlace
open Catalog

def paragraph1 : List String := ["כשברח", "וטעמא", "דברח", "הא", "לא", "ברח", "קנסינן", "למוכר", "ונקנסיה", "ללוקח", "לאו", "עכברא", "גנב", "אלא", "חורא", "גנב"]
def paragraph2 : List String := ["ואי", "לא", "עכברא", "חורא", "מאי", "קעביד", "מסתברא", "כל", "היכא", "דאיכא", "איסורא", "התם", "קנסינן"]

def words : List String := paragraph1 ++ paragraph2
abbrev enables1875 (seller buyer : Bool) := seller && buyer
abbrev target1875 (holderSeller fled : Bool) := holderSeller && !fled

theorem textualCase (s b : Bool) :
    ((words.drop 10).take 6 = ["לאו", "עכברא", "גנב", "אלא", "חורא", "גנב"] ∧
     (words.drop 16).take 6 = ["ואי", "לא", "עכברא", "חורא", "מאי", "קעביד"]) ∧
    ((enables1875 s b ≠ enables1875 false b ∧ enables1875 s b ≠ enables1875 s false) ↔ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

theorem consequence (h : Bool) :
    ((words.drop 0).take 8 = ["כשברח", "וטעמא", "דברח", "הא", "לא", "ברח", "קנסינן", "למוכר"] ∧
     (words.drop 23).take 6 = ["כל", "היכא", "דאיכא", "איסורא", "התם", "קנסינן"]) ∧
    (target1875 h true ≠ target1875 h false ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheMouseAndTheHidingPlace
