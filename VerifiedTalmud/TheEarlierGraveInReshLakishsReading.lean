import VerifiedTalmud.Catalog
/-! 54a:2. Use the time the grave received the body and the time of the command. The category is strictly earlier. The explanation uses the relative order alone. Moving both dates by the same offset preserves it. -/
namespace Talmud.TheEarlierGraveInReshLakishsReading
open Catalog

def words : List String := ["או", "במת", "זה", "אבר", "הנחלל", "מן", "המת", "או", "בקבר", "אמר", "ר\"ל", "זה", "קבר", "שלפני", "הדיבור"]

abbrev earlier128 (burial command : Nat) := burial < command

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 10).take 1 = ["ר\"ל"]) else
  false

theorem textualCase (b c : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 7).take 8 = ["או", "בקבר", "אמר", "ר\"ל", "זה", "קבר", "שלפני", "הדיבור"]) ∧
    (earlier128 b c → b ≠ c ∧ ¬ earlier128 c b) := by
  refine ⟨by decide, ?_⟩
  unfold earlier128
  omega

theorem consequence (b c k : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 11).take 4 = ["זה", "קבר", "שלפני", "הדיבור"]) ∧
    (earlier128 (b+k) (c+k) ↔ earlier128 b c) := by
  refine ⟨by decide, ?_⟩
  unfold earlier128
  omega

end Talmud.TheEarlierGraveInReshLakishsReading
