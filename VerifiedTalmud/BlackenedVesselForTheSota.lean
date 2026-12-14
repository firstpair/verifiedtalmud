import VerifiedTalmud.Catalog
/-! 15b:9–11. Rava’s ruling: like the water, the vessel must be unchanged. The first flag marks prior use for work, the second a blackened face. Rava’s question, left open. The first flag takes the view that once rejected it stays rejected, the second marks the whitened vessel. -/
namespace Talmud.BlackenedVesselForTheSota
open Catalog

def paragraph9 : List String := ["אמר", "רבה", "אמר", "קרא", "בכלי", "חרס", "כלי", "שאמרתי", "לך", "כבר"]
def paragraph10 : List String := ["אמר", "רבא", "לא", "שנו", "אלא", "שלא", "נתאכמו", "פניו", "אבל", "נתאכמו", "פניו", "פסולין", "מאי", "טעמא", "דומיא", "דמים", "מה", "מים", "שלא", "נשתנו", "אף", "כלי", "שלא", "נשתנה"]
def paragraph11 : List String := ["בעי", "רבא", "נתאכמו", "והחזירן", "לתוך", "כבשן", "האש", "ונתלבנו", "מהו", "מי", "אמרינן", "כיון", "דאידחו", "אידחו", "או", "דילמא", "כיון", "דהדור", "הדור"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev vesselFit (usedForWork blackened : Bool) := !usedForWork && !blackened
abbrev fitAgain (disqualifiedStays rewhitened : Bool) := rewhitened && !disqualifiedStays

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["רבה"]) else
  if p = «rava» then decide ((words.drop 11).take 1 = ["רבא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 4 = ["אבל", "נתאכמו", "פניו", "פסולין"]) ∧
    (vesselFit false false = true ∧ vesselFit u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rava» = true ∧
     (words.drop 43).take 10 = ["מי", "אמרינן", "כיון", "דאידחו", "אידחו", "או", "דילמא", "כיון", "דהדור", "הדור"]) ∧
    (fitAgain true r = false ∧ fitAgain false true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.BlackenedVesselForTheSota
