import VerifiedTalmud.Catalog
/-! 9:2:8–9. The definition concerns anyone remembering. Distinguish actual recollection from the mere possibility raised in the question. Compare the initial human-corpse-only reading with the argument admitting a carcass and excluding a couch or seat alone. The latter has neither kind of remains. -/
namespace Talmud.TheScopeOfTheHiddenGraveExclusion
open Catalog

def paragraph8 : List String := ["אֵי", "זֶהוּ", "קֶבֶר", "הַתְּהוֹם.", "כָּל", "שֶׁאֵין", "אָדָם", "זוֹכְרוֹ.", "וְחָשׁ", "לוֹמָר.", "שֶׁמָּא", "אֶחָד", "בְּסוֹף", "הָעוֹלָם.", "בְּחֶזְקַת", "הַחַי", "בַּחַיי.", "תִּיפְתָּר", "שֶׁמְּצָאוֹ", "קַמְצוּץ."]
def paragraph9 : List String := ["תַּנֵּי.", "אֵין", "לָךְ", "עוֹשֶׂה", "קֶבֶר", "הַתְּהוֹם", "אֶלָּא", "מֵת", "בִּלְבַד.", "הָא", "נְבֵילָה", "לֹא.", "קַל", "וָחוֹמֵר.", "וּמָה", "אִם", "הַמֵּת", "שֶׁאֵינוֹ", "עוֹשֶׂה", "מִשְׁכַּב", "וּמוֹשָׁב", "הֲרֵי", "הוּא", "עוֹשֶׂה", "קֶבֶר", "הַתְּהוֹם.", "נְבֵילָה", "שֶׁעוֹשָׂה", "מִשְׁכַּב", "וּמוֹשָׁב", "אֵינוֹ", "דִין", "שֶׁתַּעֲשֶׂה", "קֶבֶר", "הַתְּהוֹם.", "לְאֵי", "זֶה", "דָבָר", "נֶאֱמַר.", "אֵין", "לָךְ", "עוֹשֶׂה", "קֶבֶר", "הַתְּהוֹם", "אֶלָּא", "מֵת", "בִּלְבַד.", "לְהוֹצִיא", "מִשְׁכַּב", "וּמוֹשָׁב."]

def words : List String := paragraph8 ++ paragraph9
abbrev unknown404 (localMemory distantMemory : Bool) := !(localMemory || distantMemory)
abbrev scope404 (body carcass : Bool) := body || carcass

theorem textualCase (d : Bool) :
    ((words.drop 4).take 4 = ["כָּל", "שֶׁאֵין", "אָדָם", "זוֹכְרוֹ."] ∧
     (words.drop 10).take 4 = ["שֶׁמָּא", "אֶחָד", "בְּסוֹף", "הָעוֹלָם."]) ∧
    (unknown404 false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (b c : Bool) :
    ((words.drop 29).take 3 = ["הָא", "נְבֵילָה", "לֹא."] ∧
     (words.drop 67).take 3 = ["לְהוֹצִיא", "מִשְׁכַּב", "וּמוֹשָׁב."]) ∧
    (scope404 false false = false ∧ (scope404 b c ≠ b ↔ b = false ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases c <;> decide

end Talmud.TheScopeOfTheHiddenGraveExclusion
