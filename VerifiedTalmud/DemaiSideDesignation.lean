import VerifiedTalmud.Catalog
/-! 5:2:9. Designation. Nothing. -/
namespace Talmud.DemaiSideDesignation
open Catalog

def words : List String := ["הֲרֵי", "הוּא", "בְּצַד", "זֶה", "חוּלִין", "טֵבֵל.", "וְיֹאמַר", "הֲרֵי", "הוּא", "בְּצַד", "זֶה", "מַעֲשֵׂר.", "נִמְצָא", "מַקְדִּים.", "וְיֹאמַר", "הֲרֵי", "הוּא", "בְּצַד", "זֶה", "תְרוּמָה.", "נִמְצָא", "אוֹ", "פוֹחֵת", "עַל", "הַתְּרוּמָה", "אוֹ", "מוֹסִיף", "עַל", "הַתְּרוּמָה.", "מִתּוֹךְ", "שֶׁהוּא", "אוֹמֵר", "הֲרֵי", "הוּא", "בְּצַד", "זֶה", "חוּלִין", "טֵבֵל", "אוֹ", "פוֹחֵת", "מִן", "הַתְּרוּמָה", "אוֹ", "מוֹסִיף", "עַל", "הַתְּרוּמָה", "אֵין", "בְּכַךְ", "כְּלוּם."]

abbrev harm4982 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["הֲרֵי", "הוּא", "בְּצַד", "זֶה", "חוּלִין", "טֵבֵל."]) ∧
    (harm4982 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 46).take 3 = ["אֵין", "בְּכַךְ", "כְּלוּם."]) ∧
    (harm4982 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DemaiSideDesignation
