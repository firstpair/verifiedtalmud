import VerifiedTalmud.Catalog
/-! 26b:7. One resident omitted the eruv. The other four joined. Read the abbreviation as Rabbi Eliezer following the aligned explanation. Assume one effective collective declaration suffices under his view. Count distinct addresses only. -/
namespace Talmud.FourNeighborsAndOneRenunciation
open Catalog

def words : List String := ["כמאן", "אזלא", "הא", "דתניא", "חמשה", "ששרוין", "בחצר", "אחד", "ושכח", "אחד", "מהן", "ולא", "עירב", "כשהוא", "מבטל", "רשותו", "אין", "צריך", "לבטל", "רשות", "לכל", "אחד", "ואחד", "כמאן", "כר\"א"]

abbrev otherResidents (total : Nat) := total - 1
abbrev sufficient (individual : Bool) (addresses : Nat) := if individual then otherResidents 5 ≤ addresses else 1 ≤ addresses

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 24).take 1 = ["כר\"א"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 4).take 9 = ["חמשה", "ששרוין", "בחצר", "אחד", "ושכח", "אחד", "מהן", "ולא", "עירב"]) ∧
    (otherResidents 5 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 16).take 9 = ["אין", "צריך", "לבטל", "רשות", "לכל", "אחד", "ואחד", "כמאן", "כר\"א"]) ∧
    ((sufficient false n ∧ ¬ sufficient true n) ↔ 1 ≤ n ∧ n < 4) := by
  refine ⟨by decide, ?_⟩
  simp [sufficient, otherResidents] <;> omega

end Talmud.FourNeighborsAndOneRenunciation
