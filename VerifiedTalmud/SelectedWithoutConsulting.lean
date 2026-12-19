import VerifiedTalmud.Catalog
/-! 23a:1. Assume two candidates after recovery of the lost one. Model the common case by selection without consultation followed by offering. The test identifies the sufficient case used here. Use the same events for taking one sum and making the offering bought with it. The agreed branch then applies regardless of which authority is followed on consultation. -/
namespace Talmud.SelectedWithoutConsulting
open Catalog

def words : List String := ["הכל", "מודים", "שאם", "משך", "אחת", "והקריבה", "שהשניה", "מתה", "משכחת", "לה", "כגון", "שמשך", "אחת", "מהן", "והקריב", "ודברי", "הכל"]

def context22bp24 : List String := ["רישא", "רבנן", "וסיפא", "רבי", "הניחא", "לרב", "הונא", "דא\"ר", "הונא", "אמר", "רב"]
def commonCase (selected sacrificed : Bool) := selected && sacrificed
def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((context22bp24.drop 7).take 2 = ["דא\"ר", "הונא"]) else
  if p = «rav» then decide ((context22bp24.drop 9).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (chose offered : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["הכל", "מודים", "שאם", "משך", "אחת", "והקריבה"]) ∧
    (((context22bp24.drop 0).take 4 = ["רישא", "רבנן", "וסיפא", "רבי"]) ∧ (commonCase chose offered = true ↔ chose = true ∧ offered = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases chose <;> cases offered <;> decide

theorem consequence (offered : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 7 = ["כגון", "שמשך", "אחת", "מהן", "והקריב", "ודברי", "הכל"]) ∧
    (((context22bp24.drop 0).take 4 = ["רישא", "רבנן", "וסיפא", "רבי"]) ∧ (commonCase true offered = offered ∧ commonCase false offered = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases offered <;> decide

end Talmud.SelectedWithoutConsulting
