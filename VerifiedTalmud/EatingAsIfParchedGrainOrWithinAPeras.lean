import VerifiedTalmud.Catalog
/-! 12b:21. The flags mark the Sages’ view, that the eating took no longer than eating a peras, and that it was like eating parched grain. On Rabbi Meir’s view (ר"מ) only the parched-grain pace counts. On the Sages’ view he is liable when from beginning to end he took no longer than eating a peras; the parched-grain pace does not matter. -/
namespace Talmud.EatingAsIfParchedGrainOrWithinAPeras
open Catalog

def words : List String := ["מתני׳", "כמה", "ישהא", "באוכלין", "כאילו", "אוכל", "קליות", "דברי", "ר\"מ", "וחכמים", "אומרים", "עד", "שישהא", "מתחלה", "ועד", "סוף", "כדי", "אכילת", "פרס", "חייב"]

abbrev combines (sagesView withinPeras slowLikeGrain : Bool) : Bool := if sagesView then withinPeras else slowLikeGrain

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 8).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (w s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 4).take 3 = ["כאילו", "אוכל", "קליות"]) ∧
    (combines false w s = s) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

theorem consequence (w s : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 4 = ["כדי", "אכילת", "פרס", "חייב"]) ∧
    (combines true w s = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.EatingAsIfParchedGrainOrWithinAPeras
