import VerifiedTalmud.Catalog
/-! 4:9:5. The cry passed. No joy at the fall of the wicked. -/
namespace Talmud.NoJoyInTheWickedFall
open Catalog

def words : List String := ["שֶׁמָּא", "תֹאמְרוּ", "מַה", "לָּנוּ", "וְלַצָּרָה", "כול׳.", "כְּתִיב", "וְיַעֲבֹר", "הָרִינָּה", "בַּמַּחֲנֶה.", "מָהוּ", "הָרִינָּה.", "הֶרֵינֵי.", "וְכֵן", "הוּא", "אוֹמֵר", "בְּצֵאת", "לִפְנֵי", "הֶחָלוּץ", "וגו׳.", "לְלַמְּדָךְ", "שֶׁאַף", "מַפַּלַּת", "הָרְשָׁעִים", "אֵינָהּ", "שִׂמְחָה", "לִפְנֵי", "הַמָּקוֹם."]

abbrev joy3909 : Bool := false

theorem textualCase  :
    ((words.drop 6).take 4 = ["כְּתִיב", "וְיַעֲבֹר", "הָרִינָּה", "בַּמַּחֲנֶה."]) ∧
    (joy3909 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 8 = ["לְלַמְּדָךְ", "שֶׁאַף", "מַפַּלַּת", "הָרְשָׁעִים", "אֵינָהּ", "שִׂמְחָה", "לִפְנֵי", "הַמָּקוֹם."]) ∧
    (joy3909 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoJoyInTheWickedFall
