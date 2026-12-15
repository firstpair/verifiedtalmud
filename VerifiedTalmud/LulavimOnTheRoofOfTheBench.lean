import VerifiedTalmud.Catalog
/-! 44b:10. The reciter taught before Rav Naḥman that the attendants arrange them on the roof over the bench, not on the bench itself as the mishna reads. The first flag marks the roof, the second the bench beneath it. The version was recited before Rav Naḥman, who then objects to it; the reading requires both the roof and the bench, so the roof alone is not the reciter’s version. -/
namespace Talmud.LulavimOnTheRoofOfTheBench
open Catalog

def words : List String := ["מצות", "לולב", "כיצד:", "תני", "תנא", "קמיה", "דרב", "נחמן", "סודרין", "על", "גג", "האיצטבא", "א\"ל"]

abbrev reciterVersion (onRoof onBench : Bool) : Bool := onRoof && onBench

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 6).take 2 = ["דרב", "נחמן"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 8).take 4 = ["סודרין", "על", "גג", "האיצטבא"]) ∧
    (reciterVersion true true = true ∧ reciterVersion false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 3).take 5 = ["תני", "תנא", "קמיה", "דרב", "נחמן"]) ∧
    (reciterVersion r false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.LulavimOnTheRoofOfTheBench
