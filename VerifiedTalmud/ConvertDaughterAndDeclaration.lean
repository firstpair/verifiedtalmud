import VerifiedTalmud.Catalog
/-! 1:5:1. The flag marks an Israelite mother. The Mishnah applies the test even after ten generations. Its author, Rabbi Eliezer ben Yaakov, is not modeled because the catalog has two sages of that name. The flag marks someone able to say the words about the land given to him. -/
namespace Talmud.ConvertDaughterAndDeclaration
open Catalog

def words : List String := ["משנה:", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "אִשָּׁה", "בַת", "גֵּרִים", "לֹא", "תִינָּשֵׂא", "לִכְהוּנָּה", "עַד", "שֶׁתְּהֵא", "אִימָּהּ", "מִיִּשְׂרָאֵל.", "אֶחָד", "גֵּרִים", "וְאֶחָד", "עֲבָדִים", "מְשׁוּחְרָרִים", "וַאֲפִילוּ", "עַד", "עֲשָׂרָה", "דוֹרוֹת", "עַד", "שֶׁתְּהֵא", "אִימָּן", "מִיִּשְׂרָאֵל.", "הָאֶפִּיטְרוֹפִּין", "וְהָעֶבֶד", "וְהַשָּׁלִיחַ", "וְהָאִישָּׁה", "וְטוּמְטוּם", "וְאַנְדְרוֹגֻינוֹס", "מְבִיאִין", "וְלֹא", "קוֹרִין", "שֶׁאֵינָן", "יְכוֹלִין", "לוֹמַר", "אֲשֶׁר", "נָתַתָּ", "לִי", "יי."]

abbrev mayMarry (motherIsraelite : Bool) := motherIsraelite
abbrev recites (canSay : Bool) := canSay

theorem textualCase (m : Bool) :
    ((words.drop 12).take 4 = ["עַד", "שֶׁתְּהֵא", "אִימָּהּ", "מִיִּשְׂרָאֵל."]) ∧
    (mayMarry m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (c : Bool) :
    ((words.drop 35).take 3 = ["מְבִיאִין", "וְלֹא", "קוֹרִין"]) ∧
    (recites c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConvertDaughterAndDeclaration
