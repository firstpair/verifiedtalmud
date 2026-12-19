import VerifiedTalmud.Catalog
/-! 4:9:1. He is barred. Work and are paid by the other. -/
namespace Talmud.WorkersForTheBarredMan
open Catalog

def words : List String := ["משנה:", "הָיָה", "בֵיתוֹ", "לִבְנוֹת", "גְּדֵירוֹ", "לִגְדּוֹר", "שָׂדֵהוּ", "לִקְצוֹר", "הוֹלֵךְ", "אֵצֶל", "הַפּוֹעֲלִים", "וְאוֹמֵר", "אִישׁ", "פְּלוֹנִי", "מוּדָּר", "מִמֶּנּוּ", "הֲנָיָיה", "וְאֵינִי", "יוֹדֵעַ", "מַה", "אֶעֱשֶׂה.", "הֵן", "עוֹשִׂין", "עִמּוֹ", "וּבָאִין", "וְנוֹטְלִין", "שָׂכָר", "מִזֶּה."]

abbrev paidByOther3904 : Bool := true

theorem textualCase  :
    ((words.drop 12).take 9 = ["אִישׁ", "פְּלוֹנִי", "מוּדָּר", "מִמֶּנּוּ", "הֲנָיָיה", "וְאֵינִי", "יוֹדֵעַ", "מַה", "אֶעֱשֶׂה."]) ∧
    (paidByOther3904 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 7 = ["הֵן", "עוֹשִׂין", "עִמּוֹ", "וּבָאִין", "וְנוֹטְלִין", "שָׂכָר", "מִזֶּה."]) ∧
    (paidByOther3904 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WorkersForTheBarredMan
