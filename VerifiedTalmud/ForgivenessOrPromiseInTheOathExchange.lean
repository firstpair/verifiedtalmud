import VerifiedTalmud.Catalog
import VerifiedTalmud.OathSubstituteRetraction
/-! 24b:1–3. The first suggestion is waiver, encoded as some false. The reply defending Rava’s reading is a promise to pay, encoded as some true. The exchange continues 24a:27. The aligned objection at 24b:3 identifies his interpretation. No effect is recorded after an effective retraction. Compare only the type of commitment with the payment promise in the opening clause. The next reply distinguishes who controls its fulfillment. This comparison does not decide that further issue. -/
namespace Talmud.ForgivenessOrPromiseInTheOathExchange
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "באותן", "הנשבעין", "ולא", "משלמין", "דהוה", "ליה", "כמחול", "לך"]
def paragraph2 : List String := ["לא", "באותן", "הנשבעין", "ונוטלין", "דהוה", "ליה", "כאתן", "לך"]
def paragraph3 : List String := ["והא", "תנא", "ליה", "רישא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev effect1480 (collect meir withdraw : Bool) := if Talmud.OathSubstituteRetraction.stands meir withdraw then some collect else none

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 4 = ["לא", "באותן", "הנשבעין", "ונוטלין"]) else
  false

theorem textualCase (m w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 2).take 8 = ["באותן", "הנשבעין", "ולא", "משלמין", "דהוה", "ליה", "כמחול", "לך"] ∧
     (words.drop 10).take 8 = ["לא", "באותן", "הנשבעין", "ונוטלין", "דהוה", "ליה", "כאתן", "לך"]) ∧
    (effect1480 false m w ≠ effect1480 true m w ↔ m = false ∨ w = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> decide

theorem consequence (c w : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["והא", "תנא", "ליה", "רישא"]) ∧
    (effect1480 c false w = some true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.ForgivenessOrPromiseInTheOathExchange
