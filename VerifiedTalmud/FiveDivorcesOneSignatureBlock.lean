import VerifiedTalmud.Catalog
/-! 9:6:1. Assume valid signatures at the end. Delivery to each woman is still required. Assume a single form reads continuously with the signature block. -/
namespace Talmud.FiveDivorcesOneSignatureBlock
open Catalog

def words : List String := ["משנה:", "חֲמִשָּׁה", "שֶׁכָּתְבוּ", "כְּלָל", "בְּתוֹךְ", "הַגֵּט", "אִישׁ", "פְּלוֹנִי", "מְגָרֵשׁ", "פְּלוֹנִית", "וּפְלוֹנִי", "לִפְלוֹנִית", "וְהָעֵדִים", "מִלְּמַטָּן", "כּוּלָּן", "כְּשֵׁירִין", "וְיִנָּתֵן", "לְכָל", "אַחַת", "וְאַחַת.", "הָיָה", "כוֹתֵב", "טוֹפֶס", "לְכָל", "אַחַת", "וְאַחַת", "וְהָעֵדִים", "מִלְּמַטָּן", "אֶת", "שֶׁהָעֵדִים", "נִיקְרִין", "עִמּוֹ", "כָּשֵׁר."]

abbrev certified (joint : Bool) (attached i : Fin 5) := joint || (i == attached)

theorem textualCase  :
    ((words.drop 1).take 5 = ["חֲמִשָּׁה", "שֶׁכָּתְבוּ", "כְּלָל", "בְּתוֹךְ", "הַגֵּט"] ∧
     (words.drop 12).take 8 = ["וְהָעֵדִים", "מִלְּמַטָּן", "כּוּלָּן", "כְּשֵׁירִין", "וְיִנָּתֵן", "לְכָל", "אַחַת", "וְאַחַת."]) ∧
    (∀ a i : Fin 5, certified true a i = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 13 = ["הָיָה", "כוֹתֵב", "טוֹפֶס", "לְכָל", "אַחַת", "וְאַחַת", "וְהָעֵדִים", "מִלְּמַטָּן", "אֶת", "שֶׁהָעֵדִים", "נִיקְרִין", "עִמּוֹ", "כָּשֵׁר."]) ∧
    (∀ a i j : Fin 5, certified false a i = true → certified false a j = true → i = j) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FiveDivorcesOneSignatureBlock
