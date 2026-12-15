import VerifiedTalmud.Catalog
/-! 13a:1–2. The first flag marks Rabbi Meir’s view, the second that the olive-bulk was eaten over longer than it takes to eat a half-loaf. If Rabbi Meir ruled as a stringency, he makes one liable even over a long time. The flags are as before. The Rabbis’ wording assumes a time limit: one is liable only if he did not take longer than eating a half-loaf, so for them liability turns on the time. -/
namespace Talmud.RabbiMeirStringentOnEatingTime
open Catalog

def paragraph1 : List String := ["אי", "אמרת", "בשלמא", "רבי", "מאיר", "לחומרא", "היינו", "דקתני", "עד", "שישהא", "עד", "דשהי", "דיליה", "כדי", "אכילת", "פרס"]
def paragraph2 : List String := ["אלא", "אי", "אמרת", "ר'", "מאיר", "לקולא", "וחכ\"א", "אם", "שהה", "מיבעי", "ליה", "אלא", "לאו", "ש\"מ", "ר'", "מאיר", "לחומרא", "ש\"מ"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableForEating (meirsView longTime : Bool) : Bool := meirsView || !longTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 3).take 2 = ["רבי", "מאיר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 3).take 7 = ["רבי", "מאיר", "לחומרא", "היינו", "דקתני", "עד", "שישהא"]) ∧
    (liableForEating true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 23).take 4 = ["אם", "שהה", "מיבעי", "ליה"]) ∧
    (liableForEating false l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.RabbiMeirStringentOnEatingTime
