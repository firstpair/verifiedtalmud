import VerifiedTalmud.Catalog
/-! 2:8:1. Use the ordinal of the fast-day blessing. Both readings of Elijah’s plea belong with the same fifth appeal. Read the blessing beside the explanation of the repeated request. Mark Elijah’s own merit false and that of his disciples true, in order. -/
namespace Talmud.FifthAppealAtCarmel
open Catalog

def words : List String := ["משנה:", "עַל", "הַחֲמִישִׁית", "הוּא", "אוֹמֵר", "מִי", "שֶׁעָנָה", "אֶת", "אֵלִיָּהוּ", "בְּהַר", "הַכַּרְמֶל", "הוּא", "יַעֲנֶה", "אֶתְכֶם", "וְיִשְׁמַע", "בְּקוֹל", "צַעֲקַתְכֶם", "הַיּוֹם", "הַזֶּה.", "בָּרוּךְ", "אַתָּה", "ה׳", "שׁוֹמֵעַ", "תְּפִילָּה."]

def context2s8p2 : List String := ["הלכה:", "כָּתוּב", "וַיְהִי", "בַּעֲלוֹת", "הַמִּנְחָה", "וַיִּגַּשׁ", "אֵלִיָּהוּ", "הַנָּבִיא", "וַיֹּאמַר", "יי", "אֱלֹהֵי", "אַבְרָהָם", "יִצְחָק", "וְיִשְׂרָאֵל", "הַיּוֹם", "יִוָודַע", "וגו׳.", "וְאֵלִיָּהוּ", "מַקְרִיב", "בִּשְׁעַת", "אִיסּוּר", "הָבָּמוֹת.", "אָמַר", "רִבִּי", "שִׂמְלַיי.", "דִּיבִּירָא", "אָמַר", "לֵיהּ.", "וּבִדְבָרְךָ", "עָשִׂיתִי.", "וּבִדִיבּוּרְךָ", "עָשִׂיתִי.", "עֲנֵינִי", "יי", "עֲנֵינִי.", "עֲנֵינִי", "בִזִכוּתִי.", "עֲנֵינִי", "בִזְכוּת", "תַּלְמִידִי."]
def appeals : List (Nat × Bool) := [(5,false),(5,true)]

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 8).take 3 = ["אֵלִיָּהוּ", "בְּהַר", "הַכַּרְמֶל"]) else
  false

theorem textualCase  :
    (inPassage «elijah» = true ∧
     (words.drop 1).take 10 = ["עַל", "הַחֲמִישִׁית", "הוּא", "אוֹמֵר", "מִי", "שֶׁעָנָה", "אֶת", "אֵלִיָּהוּ", "בְּהַר", "הַכַּרְמֶל"]) ∧
    (appeals.map Prod.fst = [5,5]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «elijah» = true ∧
     (words.drop 11).take 3 = ["הוּא", "יַעֲנֶה", "אֶתְכֶם"] ∧
     (words.drop 22).take 2 = ["שׁוֹמֵעַ", "תְּפִילָּה."]) ∧
    (((context2s8p2.drop 35).take 5 = ["עֲנֵינִי", "בִזִכוּתִי.", "עֲנֵינִי", "בִזְכוּת", "תַּלְמִידִי."]) ∧ (appeals.map Prod.snd = [false,true] ∧ appeals.length = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FifthAppealAtCarmel
