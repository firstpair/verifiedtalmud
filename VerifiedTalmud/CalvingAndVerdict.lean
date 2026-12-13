import VerifiedTalmud.Catalog
/-! 80b:2. Conception precedes the decision throughout. Times are distinct where the text distinguishes before and after. -/
namespace Talmud.CalvingAndVerdict
open Catalog

def words : List String := ["אלא", "אמר", "רבינא", "אימא", "אם", "עד", "שלא", "נגמר", "דינה", "עיברה", "וילדה", "ולדה", "מותר", "ואם", "עד", "שלא", "נגמר", "דינה", "עיברה", "ומשנגמר", "דינה", "ילדה", "ולדה", "אסור", "עובר", "ירך", "אמו", "הוא:"]

def allowed (birth verdict : Nat) : Prop := birth < verdict

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 2 = ["אמר", "רבינא"]) else
  false

theorem change (early late verdict : Nat) (h : early < verdict) (k : verdict < late) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 8 = ["עד", "שלא", "נגמר", "דינה", "עיברה", "וילדה", "ולדה", "מותר"] ∧
     (words.drop 19).take 5 = ["ומשנגמר", "דינה", "ילדה", "ולדה", "אסור"]) ∧
    (allowed early verdict ∧ ¬ allowed late verdict) := by
  refine ⟨by decide, ?_⟩
  unfold allowed
  omega

theorem boundary (a b d : Nat) (k : b ≠ d) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 24).take 4 = ["עובר", "ירך", "אמו", "הוא:"]) ∧
    ((allowed a d ∧ ¬ allowed b d) ↔ a < d ∧ d < b) := by
  refine ⟨by decide, ?_⟩
  unfold allowed
  omega

end Talmud.CalvingAndVerdict
