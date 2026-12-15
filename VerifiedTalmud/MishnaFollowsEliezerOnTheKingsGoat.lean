import VerifiedTalmud.Catalog
/-! 24b:18–19. That offering is a sliding-scale offering, not a fixed one. The first flag is that the eater is the king; the second that Rabbi Eliezer’s view is followed. It speaks of the king, and follows Rabbi Eliezer, who says a king brings a goat, a fixed offering. The first flag is that the eater is the king; the second that Rabbi Eliezer’s view is followed. -/
namespace Talmud.MishnaFollowsEliezerOnTheKingsGoat
open Catalog

def paragraph18 : List String := ["הרי", "טמא", "שאכל", "את", "הקדש", "דקרבן", "עולה", "ויורד", "הוא"]
def paragraph19 : List String := ["בנשיא", "ורבי", "אליעזר", "היא", "דאמר", "נשיא", "מביא", "שעיר"]

def words : List String := paragraph18 ++ paragraph19
abbrev fixedOffering (king eliezer : Bool) : Bool := king && eliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 10).take 2 = ["ורבי", "אליעזר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 9 = ["הרי", "טמא", "שאכל", "את", "הקדש", "דקרבן", "עולה", "ויורד", "הוא"]) ∧
    (fixedOffering false e = false ∧ fixedOffering true true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 8 = ["בנשיא", "ורבי", "אליעזר", "היא", "דאמר", "נשיא", "מביא", "שעיר"]) ∧
    (fixedOffering true true = true ∧ fixedOffering k false = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MishnaFollowsEliezerOnTheKingsGoat
