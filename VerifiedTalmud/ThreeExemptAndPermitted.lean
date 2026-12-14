import VerifiedTalmud.Catalog
/-! 3a:2–3. Count trapping a deer, trapping a snake and lancing an abscess. The third flag records that an act is performed. Cases with no act are many and are not counted. -/
namespace Talmud.ThreeExemptAndPermitted
open Catalog

def paragraph2 : List String := ["מי", "איכ'", "בכולי", "שבת", "פטור", "ומותר", "והאמר", "שמואל", "כל", "פטורי", "דשבת", "פטור", "אבל", "אסור", "בר", "מהני", "תלת", "דפטור", "ומותר", "צידת", "צבי", "וצידת", "נחש", "ומפיס", "מורסא"]
def paragraph3 : List String := ["כי", "איצטריך", "ליה", "לשמואל", "פטורי", "דקא", "עביד", "מעשה", "פטורי", "דלא", "קא", "עביד", "מעשה", "איכא", "טובא"]

def words : List String := paragraph2 ++ paragraph3
abbrev listed (exempt permitted act : Bool) := exempt && permitted && act

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 11 = ["בר", "מהני", "תלת", "דפטור", "ומותר", "צידת", "צבי", "וצידת", "נחש", "ומפיס", "מורסא"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     (words.drop 29).take 4 = ["פטורי", "דקא", "עביד", "מעשה"]) ∧
    (listed true true a = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ThreeExemptAndPermitted
