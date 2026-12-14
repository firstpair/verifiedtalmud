import VerifiedTalmud.Catalog
/-! 28b:10–11. For Rabbi Yishmael, who counts harvests, yes; for the Rabbis, who count years, no. Gathering the grain, harvesting the olives and gathering the summer fruit count as three years even within one year. -/
namespace Talmud.ThreeHarvestsForRabbiYishmael
open Catalog

def paragraph10 : List String := ["אכלה", "תלתא", "פירי", "בתלתא", "ירחי", "כגון", "אספסתא", "ליהוי", "חזקה", "מאן", "הולכי", "אושא", "ר'", "ישמעאל", "לר'", "ישמעאל", "הכי", "נמי"]
def paragraph11 : List String := ["דתנן", "רבי", "ישמעאל", "אומר", "בד\"א", "בשדה", "הלבן", "אבל", "בשדה", "אילן", "כנס", "את", "תבואתו", "ומסק", "את", "זיתיו", "וכנס", "את", "קייצו", "הרי", "אלו", "ג'", "שנים"]

def words : List String := paragraph10 ++ paragraph11
abbrev counts (ishmaelView : Bool) (harvests years : Nat) : Bool := (ishmaelView && decide (3 ≤ harvests)) || decide (3 ≤ years)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 20).take 2 = ["ישמעאל", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 9 = ["אכלה", "תלתא", "פירי", "בתלתא", "ירחי", "כגון", "אספסתא", "ליהוי", "חזקה"]) ∧
    (counts true 3 0 = true ∧ counts false 3 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 28).take 9 = ["כנס", "את", "תבואתו", "ומסק", "את", "זיתיו", "וכנס", "את", "קייצו"]) ∧
    (counts true 3 1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeHarvestsForRabbiYishmael
