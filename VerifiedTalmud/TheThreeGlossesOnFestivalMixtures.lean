import VerifiedTalmud.Catalog
/-! 3:1:5–7. Classify the stated purpose of an addition within these three glosses. None marks the absence of a purpose in the short zythum gloss. The dyers’ preparation is explained by absorption of color. -/
namespace Talmud.TheThreeGlossesOnFestivalMixtures
open Catalog

def paragraph5 : List String := ["חוֹמֶץ", "הָאֲדוֹמִי.", "בְּסִימָה", "דְרוּמִיָּא.", "בָּרִאשׁוֹנָה", "שֶׁהָיוּ", "עוֹשִׂין", "יַיִן", "בְּטָהֳרָה", "לִנְסָכִים", "לֹא", "הָיָה", "יַיִן", "מַחְמִיץ.", "וָהֲווֹן", "יְהָבִין", "בְּגַוֵּיהּ", "שְׂעָרִין", "בְּגִין", "דְּיִחְמַע.", "וַהֲווֹ", "צְוָוחִין", "לֵיהּ", "בְּסִימָה", "דְרוּמִיָּה."]
def paragraph6 : List String := ["זִיתוֹס", "הַמִּצְרִי.", "זַיְיתִיָּה."]
def paragraph7 : List String := ["וְזִימֵי", "שֶׁלְצַבָּעִין.", "דּוּ", "יְהַב", "בְּגַוֵּיהּ", "קוּצָם", "בְּגִין", "דִּיקְלוֹט", "צִיבְעָא."]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
inductive Mixture where | vinegar | zythum | dye deriving DecidableEq
open Mixture
inductive Purpose where | souring | absorption deriving DecidableEq
open Purpose
abbrev explained : Mixture → Option Purpose | vinegar => some souring | zythum => none | dye => some absorption

theorem textualCase (m : Mixture) :
    ((words.drop 0).take 2 = ["חוֹמֶץ", "הָאֲדוֹמִי."] ∧
     (words.drop 14).take 6 = ["וָהֲווֹן", "יְהָבִין", "בְּגַוֵּיהּ", "שְׂעָרִין", "בְּגִין", "דְּיִחְמַע."]) ∧
    (explained m = some souring ↔ m = vinegar) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    ((words.drop 25).take 3 = ["זִיתוֹס", "הַמִּצְרִי.", "זַיְיתִיָּה."] ∧
     (words.drop 28).take 2 = ["וְזִימֵי", "שֶׁלְצַבָּעִין."] ∧
     (words.drop 34).take 3 = ["בְּגִין", "דִּיקְלוֹט", "צִיבְעָא."]) ∧
    (explained zythum = none ∧ explained dye = some absorption ∧ explained dye ≠ explained vinegar) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheThreeGlossesOnFestivalMixtures
