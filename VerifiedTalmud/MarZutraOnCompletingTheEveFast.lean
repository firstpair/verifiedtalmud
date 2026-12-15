import VerifiedTalmud.Catalog
/-! 41b:4. First flag: the fast falls on the eve of Shabbat or a Festival; second: the halakha Mar Zutra expounded in Rav Huna’s name applies. On an ordinary day the fast is completed anyway; on the eve it is completed only by that ruling. First flag: the day is a Shabbat eve; second: fasting on it is forbidden. The ruling “one fasts and completes” presupposes that fasting on the eve is not forbidden. -/
namespace Talmud.MarZutraOnCompletingTheEveFast
open Catalog

def words : List String := ["דרש", "מר", "זוטרא", "משמיה", "דרב", "הונא", "הלכה", "מתענין", "ומשלימין:"]

abbrev completes (shabbatEve ruling : Bool) : Bool := !shabbatEve || ruling
abbrev fastsAtAll (shabbatEve forbidden : Bool) : Bool := !(shabbatEve && forbidden)

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["מר", "זוטרא"]) else
  if p = «rav-huna» then decide ((words.drop 4).take 2 = ["דרב", "הונא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 6 = ["דרש", "מר", "זוטרא", "משמיה", "דרב", "הונא"]) ∧
    (completes true true = true ∧ completes false r = true ∧ completes true false = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (f : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 6).take 2 = ["הלכה", "מתענין"]) ∧
    (fastsAtAll true false = true ∧ fastsAtAll true true = false ∧ fastsAtAll false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.MarZutraOnCompletingTheEveFast
