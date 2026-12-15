import VerifiedTalmud.Catalog
/-! 9a:9. Use discrete units for a log of oil and assume the remaining amount does not exceed capacity. Fix the same stage before pouring. Test the required addition without extending the permission to later stages. -/
namespace Talmud.RefillingTheLogBeforePouring
open Catalog

def words : List String := ["איתיביה", "ר'", "יוחנן", "לרשב\"ל", "חסר", "הלוג", "אם", "עד", "שלא", "יצק", "ימלאנו", "תיובתא:"]

abbrev refill (capacity remaining : Nat) := capacity - remaining

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 1 = ["לרשב\"ל"]) else
  false

theorem textualCase (r c : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 7 = ["חסר", "הלוג", "אם", "עד", "שלא", "יצק", "ימלאנו"]) ∧
    (r ≤ c → r + refill c r = c) := by
  refine ⟨by decide, ?_⟩
  unfold refill; omega

theorem consequence (a c r : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 8 = ["חסר", "הלוג", "אם", "עד", "שלא", "יצק", "ימלאנו", "תיובתא:"]) ∧
    (a < refill c r → r+a < c) := by
  refine ⟨by decide, ?_⟩
  unfold refill; omega

end Talmud.RefillingTheLogBeforePouring
