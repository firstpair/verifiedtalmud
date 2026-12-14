import VerifiedTalmud.Catalog
/-! 13a:5–6. “It”: it and not its offspring; without Rabbi Yehuda’s view (first flag false) it never does. He reads “shall be” to include the offspring; on his view it turns on that verse (second flag). The Rabbis use it to include an unwitting substitution. -/
namespace Talmud.OffspringAndSubstitution
open Catalog

def paragraph5 : List String := ["ואין", "הולד", "עושה", "תמורה", "דאמר", "קרא", "הוא", "הוא", "ולא", "ולד"]
def paragraph6 : List String := ["ר'", "יהודה", "אומר", "הולד", "עושה", "תמורה", "דאמר", "קרא", "יהיה", "לרבות", "את", "הולד", "ורבנן", "לרבות", "שוגג", "כמזיד"]

def words : List String := paragraph5 ++ paragraph6
abbrev offspringSubstitutes (yehudaView extraVerse : Bool) := yehudaView && extraVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 11).take 3 = ["יהודה", "אומר", "הולד"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 4 = ["ואין", "הולד", "עושה", "תמורה"]) ∧
    (offspringSubstitutes false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 18).take 4 = ["יהיה", "לרבות", "את", "הולד"]) ∧
    (offspringSubstitutes true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.OffspringAndSubstitution
