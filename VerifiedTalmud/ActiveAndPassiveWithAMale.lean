import VerifiedTalmud.Catalog
/-! 3a:11–12. Counting men leaves out the woman with an animal, one short; counting women leaves out lying with a male and with an animal, two short. The mishna counts men and teaches one who lies with a male and causes a male to lie with him, following Rabbi Yishmael, who makes him liable twice. -/
namespace Talmud.ActiveAndPassiveWithAMale
open Catalog

def paragraph11 : List String := ["אי", "בגברי", "דל", "האשה", "הנרבעת", "ובצרא", "לה", "חדא", "אי", "בנשי", "קחשיב", "דל", "מינהון", "הבא", "על", "הזכור", "ועל", "הבהמה", "ובצרי", "להו", "תרתי"]
def paragraph12 : List String := ["א\"ר", "יוחנן", "לעולם", "תנא", "גברי", "קחשיב", "ותני", "הכי", "הבא", "על", "הזכור", "והביא", "זכור", "עליו", "ור'", "ישמעאל", "היא", "דאמר", "חייב", "שתים"]

def words : List String := paragraph11 ++ paragraph12
abbrev shortfall (countingMen : Bool) : Nat := if countingMen then 1 else 2
abbrev offenses (yishmaelView : Bool) : Nat := if yishmaelView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 3 = ["א\"ר", "יוחנן", "לעולם"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 35).take 3 = ["ור'", "ישמעאל", "היא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 3 = ["ובצרא", "לה", "חדא"]) ∧
    (shortfall true = 1 ∧ shortfall false = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 35).take 6 = ["ור'", "ישמעאל", "היא", "דאמר", "חייב", "שתים"]) ∧
    (offenses true = 2 ∧ offenses false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ActiveAndPassiveWithAMale
