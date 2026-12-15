import VerifiedTalmud.Catalog
/-! 23a:17. Compare the responses to the explicit name and to the shorter identification in the study hall. Read the final four words as the proverb quoted by Rava. This identifies its terms without turning them into a universal rule. -/
namespace Talmud.HonisTwoUnrecognizedIntroductions
open Catalog

def words : List String := ["אזל", "לביתיה", "אמר", "להו", "בריה", "דחוני", "המעגל", "מי", "קיים", "אמרו", "ליה", "בריה", "ליתא", "בר", "בריה", "איתא", "אמר", "להו", "אנא", "חוני", "המעגל", "לא", "הימנוהו", "אזל", "לבית", "המדרש", "שמעינהו", "לרבנן", "דקאמרי", "נהירן", "שמעתתין", "כבשני", "חוני", "המעגל", "דכי", "הוי", "עייל", "לבית", "מדרשא", "כל", "קושיא", "דהוו", "להו", "לרבנן", "הוה", "מפרק", "להו", "אמר", "להו", "אנא", "ניהו", "לא", "הימנוהו", "ולא", "עבדי", "ליה", "יקרא", "כדמבעי", "ליה", "חלש", "דעתיה", "בעי", "רחמי", "ומית", "אמר", "רבא", "היינו", "דאמרי", "אינשי", "או", "חברותא", "או", "מיתותא"]

abbrev replies := words.filter (fun w => w == "הימנוהו")
abbrev home := (words.drop 21).take 2
abbrev hall := (words.drop 51).take 2

def inPassage (p : Person) : Bool :=
  if p = «choni-hameagel1» then decide ((words.drop 19).take 2 = ["חוני", "המעגל"]) else
  if p = «rava» then decide ((words.drop 65).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «choni-hameagel1» = true ∧
     inPassage «rava» = true ∧
     (words.drop 18).take 5 = ["אנא", "חוני", "המעגל", "לא", "הימנוהו"] ∧
     (words.drop 49).take 4 = ["אנא", "ניהו", "לא", "הימנוהו"]) ∧
    (home = ["לא","הימנוהו"] ∧ hall = home ∧ replies.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «choni-hameagel1» = true ∧
     inPassage «rava» = true ∧
     (words.drop 64).take 9 = ["אמר", "רבא", "היינו", "דאמרי", "אינשי", "או", "חברותא", "או", "מיתותא"]) ∧
    (words.reverse.take 4 = ["מיתותא","או","חברותא","או"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HonisTwoUnrecognizedIntroductions
