import VerifiedTalmud.Catalog
/-! 4:11:1–2. The first flag marks the story of Reuben, the second the second account of the golden calf. Both are read without translation; the story of Tamar and the first account of the calf are read and translated. The first flag marks that the wise told, the second that they concealed. For telling and not concealing, the land was given to them alone. -/
namespace Talmud.StoriesReadAndNotTranslated
open Catalog

def paragraph1 : List String := ["משנה:", "מַעֲשֵׂה", "רְאוּבֵן", "נִקְרָא", "וְלֹא", "מִיתַּרְגֵּם.", "מַעֲשֵׂה", "תָּמָר", "נִקְרָא", "וּמִיתַּרְגֵּם.", "מַעֲשֵׂה", "עֵגֶל", "הָרִאשׁוֹן", "נִקְרָא", "וּמִיתַּרְגֵּם.", "וְהַשֵּׁנִי", "נִקְרָא", "וְלֹא", "מִיתַּרְגֵּם.", "בִּרְכַּת", "כֹּהֲנִים", "וּמַעֲשֵׂה", "דָּוִד", "וְאַמְנוֹן", "לֹא", "נִיקְרִין", "וְלֹא", "מִיתַּרְגְּמִין."]
def paragraph2 : List String := ["הלכה:", "אֲשֶׁר", "חֲכָמִים", "יַגִּידוּ", "וְלֹא", "כִחֲדוּ", "מֵאֲבוֹתָם.", "מַה", "שָׂכָר", "נָטְלוּ", "עַל", "כָּךְ.", "לָהֶם", "לְבַדָּם", "נִתְּנָה", "הָאָרֶץ", "וְלֹא", "עָבַר", "זָר", "בְּתוֹכָם."]

def words : List String := paragraph1 ++ paragraph2
abbrev translatedAloud (reuben secondCalf : Bool) : Bool := !reuben && !secondCalf
abbrev rewarded (wiseTold concealed : Bool) : Bool := wiseTold && !concealed

theorem textualCase (c : Bool) :
    ((words.drop 1).take 5 = ["מַעֲשֵׂה", "רְאוּבֵן", "נִקְרָא", "וְלֹא", "מִיתַּרְגֵּם."]) ∧
    (translatedAloud true c = false ∧ translatedAloud false false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (t : Bool) :
    ((words.drop 40).take 4 = ["לָהֶם", "לְבַדָּם", "נִתְּנָה", "הָאָרֶץ"]) ∧
    (rewarded true false = true ∧ rewarded t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.StoriesReadAndNotTranslated
