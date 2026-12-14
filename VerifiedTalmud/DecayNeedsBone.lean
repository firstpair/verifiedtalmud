import VerifiedTalmud.Catalog
/-! 51a:2. Read Ulla’s three sources jointly, as the resolution of Rava’s objection does. The revised reading of the cited teaching keeps flesh alone pure. This agrees with the joint requirement. -/
namespace Talmud.DecayNeedsBone
open Catalog

def words : List String := ["אמר", "עולא", "אין", "רקב", "אלא", "הבא", "מן", "הבשר", "ומן", "הגידים", "ומן", "העצמות", "איתיביה", "רבא", "לעולא", "רקב", "הבא", "מן", "הבשר", "טהור", "הא", "מן", "העצם", "טמא", "ואע\"ג", "דליכא", "בשר", "אימא", "הכי", "רקב", "הבא", "מן", "הבשר", "טהור", "עד", "שיש", "עצם", "בבשר"]

abbrev decay (flesh sinews bones : Bool) := flesh && sinews && bones

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rava» then decide ((words.drop 13).take 1 = ["רבא"]) else
  false

theorem textualCase (f s b : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     (words.drop 2).take 10 = ["אין", "רקב", "אלא", "הבא", "מן", "הבשר", "ומן", "הגידים", "ומן", "העצמות"]) ∧
    (decay f s b = true ↔ f = true ∧ s = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rava» = true ∧
     (words.drop 29).take 9 = ["רקב", "הבא", "מן", "הבשר", "טהור", "עד", "שיש", "עצם", "בבשר"]) ∧
    (decay true s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.DecayNeedsBone
