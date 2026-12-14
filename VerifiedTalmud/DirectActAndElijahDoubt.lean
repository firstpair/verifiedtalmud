import VerifiedTalmud.Catalog
/-! 33b:11–12. The flag marks a direct act as opposed to an indirect cause. The second flag marks a case in which Elijah might yet declare the animal pure. Here the animal would die if left, so that ground is absent. -/
namespace Talmud.DirectActAndElijahDoubt
open Catalog

def paragraph11 : List String := ["ממאי", "דלמא", "עד", "כאן", "לא", "קאמר", "ר\"מ", "התם", "דקא", "עביד", "בידים", "אבל", "הכא", "דגרמא", "כרבי", "יהושע", "סבירא", "ליה"]
def paragraph12 : List String := ["ועד", "כאן", "לא", "קאמר", "רבי", "אליעזר", "התם", "אלא", "שמא", "יבא", "אליהו", "ויטהרנה", "אבל", "הכא", "דאי", "שביק", "ליה", "מיית", "כרבנן", "סבירא", "ליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev meirForbids (direct : Bool) := direct
abbrev eliezerForbids (mayBeCleared : Bool) := mayBeCleared

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 14).take 2 = ["כרבי", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 3 = ["רבי", "אליעזר", "התם"]) else
  if p = «elijah» then decide ((words.drop 28).take 1 = ["אליהו"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 8).take 3 = ["דקא", "עביד", "בידים"]) ∧
    (meirForbids d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d c : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «elijah» = true ∧
     (words.drop 26).take 4 = ["שמא", "יבא", "אליהו", "ויטהרנה"] ∧
     (words.drop 32).take 4 = ["דאי", "שביק", "ליה", "מיית"]) ∧
    ((meirForbids d = false ∧ eliezerForbids c = false) ↔ (d || c) = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases c <;> decide

end Talmud.DirectActAndElijahDoubt
