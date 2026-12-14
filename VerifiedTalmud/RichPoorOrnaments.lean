import VerifiedTalmud.Catalog
/-! 57b:13. A true flag marks wealthy women and precious metal. Silver and gold are grouped as precious. -/
namespace Talmud.RichPoorOrnaments
open Catalog

def words : List String := ["אמר", "רב", "הונא", "עניות", "עושין", "אותן", "של", "מיני", "צבעונין", "עשירות", "עושין", "אותן", "של", "כסף", "ושל", "זהב:"]

abbrev precious (rich : Bool) := rich

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 0).take 3 = ["אמר", "רב", "הונא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 3).take 6 = ["עניות", "עושין", "אותן", "של", "מיני", "צבעונין"]) ∧
    (precious r = false ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-huna» = true ∧
     (words.drop 9).take 7 = ["עשירות", "עושין", "אותן", "של", "כסף", "ושל", "זהב:"]) ∧
    (precious a ≠ precious b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RichPoorOrnaments
