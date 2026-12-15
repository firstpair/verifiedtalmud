import VerifiedTalmud.Catalog
/-! 12b:7–8. First flag: he was hired specifically to collect found items; second: he found something. Only then is the find the employer’s, as with fish stranded on a flooded shore. First flag: she has grown two hairs (adulthood); second: her father is alive. A Hebrew maidservant who reaches adulthood goes free, so one still serving has not. -/
namespace Talmud.HiredToGatherStrandedFish
open Catalog

def paragraph7 : List String := ["רב", "פפא", "אמר", "כגון", "ששכרו", "ללקט", "מציאות", "והיכי", "דמי", "דאקפי", "אגמא", "בכוורי:"]
def paragraph8 : List String := ["האי", "שפחה", "היכי", "דמי", "אי", "דאייתי", "שתי", "שערות", "מאי", "בעיא", "גביה"]

def words : List String := paragraph7 ++ paragraph8
abbrev employerTakes (hiredToCollect found : Bool) : Bool := hiredToCollect && found
abbrev stillServes (twoHairs : Bool) (fatherAlive : Bool) : Bool := !twoHairs && fatherAlive

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 4 = ["כגון", "ששכרו", "ללקט", "מציאות"]) ∧
    (employerTakes true true = true ∧ employerTakes false f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 16).take 7 = ["אי", "דאייתי", "שתי", "שערות", "מאי", "בעיא", "גביה"]) ∧
    (stillServes true f = false ∧ stillServes false true = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.HiredToGatherStrandedFish
