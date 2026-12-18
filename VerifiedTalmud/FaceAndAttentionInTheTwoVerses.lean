import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:5:6. Read the two verses through the concluding gloss. True denotes upward, false downward. A uniform orientation fails. The face turns upward while eyes and attention remain directed below. -/
namespace Talmud.FaceAndAttentionInTheTwoVerses
open Catalog

def words : List String := ["כָּתוּב", "אֶחָד", "אוֹמֵר", "אֵלֵךְ", "וְאָשׁוּבָה", "אֶל", "מְקוֹמִי.", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "וְהָיוּ", "עֵינַי", "וְלִבִּי", "שָׁם", "כָּל", "הַיָּמִים.", "הָא", "כֵּיצַד", "פָּנָיו", "לְמַעְלָה", "וְעֵינָיו", "וְלִבּוֹ", "לְמַטָּה."]

abbrev directions362 (face eyes heart : Bool) := face && !eyes && !heart


def participant (p : Person) : Bool :=
  if p = «hoshea-(the-prophet)» then decide ((words.drop 3).take 4 = ["אֵלֵךְ", "וְאָשׁוּבָה", "אֶל", "מְקוֹמִי."]) else
  false

theorem textualCase (d : Bool) :
    (participant «hoshea-(the-prophet)» = true) ∧
    (((words.drop 3).take 4 = ["אֵלֵךְ", "וְאָשׁוּבָה", "אֶל", "מְקוֹמִי."] ∧
     (words.drop 10).take 6 = ["וְהָיוּ", "עֵינַי", "וְלִבִּי", "שָׁם", "כָּל", "הַיָּמִים."]) ∧
    (directions362 d d d = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (f e h : Bool) :
    (participant «hoshea-(the-prophet)» = true) ∧
    (((words.drop 18).take 5 = ["פָּנָיו", "לְמַעְלָה", "וְעֵינָיו", "וְלִבּוֹ", "לְמַטָּה."]) ∧
    (directions362 f e h = true ↔ f = true ∧ e = false ∧ h = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases f <;> cases e <;> cases h <;> decide

end Talmud.FaceAndAttentionInTheTwoVerses
