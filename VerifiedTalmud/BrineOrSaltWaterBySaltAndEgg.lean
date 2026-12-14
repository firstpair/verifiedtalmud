import VerifiedTalmud.Catalog
/-! 14:2:2. The first flag marks a mixture that needs a craftsman (brine), the second that it is salt water. Only salt water, which needs no craftsman, may be made. The flag is each test’s sign: for Rav Huna added salt dissolving, for Rebbi Abbahu an egg sinking. With the sign it is salt water, without it brine. Rav Huna (רב חונא, JT spelling) is linked to rav-huna. -/
namespace Talmud.BrineOrSaltWaterBySaltAndEgg
open Catalog

def words : List String := ["הלכה:", "ב׳.", "אֵין", "עוֹשִׂין", "הִילְמִי", "בַּשַּׁבָּת.", "מַה", "בֵין", "הִילְמִי", "וּמַה", "בֵין", "מֵי", "מֶלַח.", "הִילְמִי", "צְרִיכָה", "אוּמָן.", "מֵי", "מֶלַח", "אֵין", "צְרִיכָה", "אוּמָן.", "רַב", "חוּנָא", "אָמַר.", "כָּל", "שֶׁנּוֹתְנִין", "לְתוֹכָהּ", "מֶלַח", "וְהִיא", "נִשְׁרִית", "זוֹ", "הִיא", "מֵי", "מֶלַח.", "וְשֶׁאֵינָהּ", "נִשְׁרִית", "זוֹ", "הִיא", "הִילְמִי.", "אָמַר", "רִבִּי", "אַבָּהוֹ.", "כָּל", "שֶׁנּוֹתְנִים", "לְתוֹכָהּ", "בֵּיצָה", "וְהִיא", "שׁוֹקַעַת", "זוֹ", "הִיא", "מֵי", "מֶלַח.", "וְשֶׁאֵינָהּ", "שׁוֹקַעַת", "זוֹ", "הִיא", "הִילְמִי."]

abbrev saltWaterByHuna (saltDissolves : Bool) : Bool := saltDissolves
abbrev saltWaterByAbbahu (eggSinks : Bool) : Bool := eggSinks
abbrev mayMake (craftsmanNeeded : Bool) : Bool := !craftsmanNeeded
abbrev test (p : Person) (sign : Bool) : Bool := if p = «rav-huna» then saltWaterByHuna sign else if p = «rabbi-abahu» then saltWaterByAbbahu sign else false

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 21).take 3 = ["רַב", "חוּנָא", "אָמַר."]) else
  if p = «rabbi-abahu» then decide ((words.drop 39).take 3 = ["אָמַר", "רִבִּי", "אַבָּהוֹ."]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 13).take 8 = ["הִילְמִי", "צְרִיכָה", "אוּמָן.", "מֵי", "מֶלַח", "אֵין", "צְרִיכָה", "אוּמָן."]) ∧
    ((mayMake c && s) = true ↔ (c = false ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (x : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 42).take 10 = ["כָּל", "שֶׁנּוֹתְנִים", "לְתוֹכָהּ", "בֵּיצָה", "וְהִיא", "שׁוֹקַעַת", "זוֹ", "הִיא", "מֵי", "מֶלַח."]) ∧
    ((test «rav-huna» x = x) ∧ (test «rabbi-abahu» x = x)) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BrineOrSaltWaterBySaltAndEgg
