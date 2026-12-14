import VerifiedTalmud.Catalog
/-! 15b:7. The first flag says the ruling follows Rabbi Yosei, the second that the day is the one before. According to the first tanna fasting is allowed both before and after. Rabbi Yosei, the Tanna Rabbi Yosei ben Ḥalafta, forbids the day before and allows the day after. -/
namespace Talmud.FastingBeforeAndAfter
open Catalog

def words : List String := ["דלא", "להתענאה", "לפניו", "ולאחריו", "מותר", "ר'", "יוסי", "אומר", "לפניו", "אסור", "לאחריו", "מותר"]

abbrev fastAllowed (followsYosei before : Bool) : Bool := !followsYosei || !before

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 5).take 3 = ["ר'", "יוסי", "אומר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 2).take 3 = ["לפניו", "ולאחריו", "מותר"]) ∧
    (fastAllowed false b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (y b : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 8).take 4 = ["לפניו", "אסור", "לאחריו", "מותר"]) ∧
    (fastAllowed y b = false ↔ y = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases b <;> decide

end Talmud.FastingBeforeAndAfter
