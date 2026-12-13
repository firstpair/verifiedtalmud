import VerifiedTalmud.Catalog
/-! 31a:7. The explanation given by Rabbi Yoḥanan locates the relevant intent at the lifting. A decision after lifting fails that test even if it precedes the eventual exit. Changing the test from lifting to exit would add precisely the decisions in the intervening interval, including the endpoint at exit. -/
namespace Talmud.YohananOnAChangeOfDestination
open Catalog

def words : List String := ["וכי", "האי", "גוונא", "מי", "חייב", "והאמר", "רב", "סימון", "אמר", "רבי", "אמי", "אמר", "רבי", "יוחנן", "המפנה", "חפצים", "מזוית", "לזוית", "ונמלך", "עליהם", "והוציאן", "פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]

def originalIntent (decision lift : Nat) := decision ≤ lift

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 9).take 2 = ["רבי", "אמי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 12).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase (l d e : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 8 = ["המפנה", "חפצים", "מזוית", "לזוית", "ונמלך", "עליהם", "והוציאן", "פטור"] ∧
     (words.drop 22).take 6 = ["שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]) ∧
    (l < d → d ≤ e → ¬ originalIntent d l ∧ originalIntent d e) := by
  refine ⟨by decide, ?_⟩
  unfold originalIntent
  omega

theorem consequence (d e l : Nat) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 18).take 10 = ["ונמלך", "עליהם", "והוציאן", "פטור", "שלא", "היתה", "עקירה", "משעה", "ראשונה", "לכך"]) ∧
    ((originalIntent d e ∧ ¬ originalIntent d l) ↔ l < d ∧ d ≤ e) := by
  refine ⟨by decide, ?_⟩
  unfold originalIntent
  omega

end Talmud.YohananOnAChangeOfDestination
