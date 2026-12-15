import VerifiedTalmud.Catalog
/-! 7a:12. The first flag marks Rabbi Meir’s view, the second an inspection that leads to leniency. Rabbi Meir allows inspection for leniency, not for stringency. They allow no inspection at all, neither for leniency nor for stringency. -/
namespace Talmud.InspectingLeprousMarksOnTheFestival
open Catalog

def words : List String := ["מתני׳", "ר'", "מאיר", "אומר", "רואין", "את", "הנגעים", "(בתחילה)", "להקל", "אבל", "לא", "להחמיר", "וחכמים", "אומרים", "לא", "להקל", "ולא", "להחמיר:"]

abbrev inspects (followsMeir lenient : Bool) : Bool := followsMeir && lenient

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 1).take 3 = ["ר'", "מאיר", "אומר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 1).take 6 = ["ר'", "מאיר", "אומר", "רואין", "את", "הנגעים"]) ∧
    (inspects true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 5 = ["וחכמים", "אומרים", "לא", "להקל", "ולא"]) ∧
    (inspects false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InspectingLeprousMarksOnTheFestival
