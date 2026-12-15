import VerifiedTalmud.Catalog
/-! 94a:13. “I will ascend above the heights of the clouds; I will be like the Most High”; the flags mark the claim and the speaker’s mortality. It called him wicked son of wicked; the rebuke depends on the claim, and the answer continues past this range. The wicked man, Nebuchadnezzar, is not named in the Hebrew here. -/
namespace Talmud.IWillAscendAboveTheClouds
open Catalog

def words : List String := ["ת\"ש", "דאמר", "ר'", "יוחנן", "בן", "זכאי", "מה", "תשובה", "השיבתו", "בת", "קול", "לאותו", "רשע", "בשעה", "שאמר", "(ישעיהו", "יד,", "יד)", "אעלה", "על", "במתי", "עב", "אדמה", "לעליון", "יצתה", "בת", "קול", "ואמרה", "לו", "רשע", "בן", "רשע"]

abbrev rebuked (claimsDivinity mortal : Bool) : Bool := claimsDivinity && mortal

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 2).take 4 = ["ר'", "יוחנן", "בן", "זכאי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 18).take 6 = ["אעלה", "על", "במתי", "עב", "אדמה", "לעליון"]) ∧
    (rebuked true true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (c m : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 27).take 5 = ["ואמרה", "לו", "רשע", "בן", "רשע"]) ∧
    (rebuked false m = false ∧ rebuked c true = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

end Talmud.IWillAscendAboveTheClouds
