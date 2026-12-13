import VerifiedTalmud.Catalog
/-! 1:9:7. Compare Rabbi Yoḥanan’s direction to leave the vineyards fallow with the reported exception where Jewish cultivators are unavailable. That lack of cultivators is exactly where the two answers differ. Under these two responses a permitted lease entails both using the exception and the absence of local Jewish cultivators. -/
namespace Talmud.VineyardLeasingLocalException
open Catalog

def words : List String := ["רִבִּי", "סִימוֹן", "הָיוּ", "לוֹ", "נוֹטְעֵי", "כְרָמִים", "בְּהַר", "הַמֶּלֶךְ.", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן.", "אָמַר", "לֵיהּ.", "יָבוֹרוּ", "וְאַל", "תַּשְׂכִּירֵם", "לְגוֹי.", "שָׁאַל", "לְרִבִּי", "יְהוֹשֻׁעַ.", "מָהוּ", "לְהַשְׂכִּירָן", "לְגוּי.", "וְשָׁרָא", "לֵיהּ", "רִבִּי", "יְהוֹשֻׁעַ", "מְקוֹם", "שֶׁאֵין", "יִשְׂרָאֵל", "מְצוּיִין.", "כְּהָדָא", "בְסוּרְיָא.", "הָדָא", "סוּרְיָא", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "רִבִּי", "חַגַּיי", "נְחַת", "לְחָמץ.", "אֲתוֹן", "וּשְׁאָלוֹן", "לֵיהּ.", "אִילֵּין", "דְּבַר", "עַשְׁתּוֹר", "בְּגִין", "דְּלֵית", "יִשְׂרָאֵל", "שְׁכִיחִין", "וַאֲנָן", "מוֹגְרִין", "לָעַמָּמִין", "מָהוּ", "לְעַשֵּׂר", "עַל", "יְדֵיהֶם.", "שָׁלַח", "שָׁאַל", "לְרִבִּי", "זְעִירָא.", "שָׁאַל", "רִבִּי", "זְעִירָא", "לְרִבִּי", "אִמִּי.", "אָמַר", "לֵיהּ.", "רִבִּי.", "מָהוּ", "לְעַשֵּׂר.", "אָמַר", "לֵיהּ.", "אֵינוֹ", "צָרִיךְ", "לְעַשֵּׂר", "עַל", "יְדֵיהֶם.", "מִנָּהּ", "אַתְּ", "ר׳", "שמעון", "לְהַשְׂכִּיר", "כְּרִבִּי", "יוֹסֵי.", "וְעוֹד", "מִן", "הָדָא", "דָּמַר", "רִבִּי", "חֲנִינָה", "ר׳", "אבהו", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ.", "אַבָּא", "הֲוָה", "לֵיהּ", "עוֹבְדָא", "וּשְׁלַח", "שְׁאַל", "לְרִבִּי", "חִיָיה", "לְרִבִּי", "יָסָא", "לְרִבִּי", "אִמִּי", "וְהוֹרוֹן", "לֵיהּ", "לְהַשְׂכִּיר", "כְּרִבִּי", "יוֹסֵי.", "הָא", "לְעַשֵּׂר", "אֵין", "מְעַשְּׂרִין", "עַל", "יְדֵיהֶן."]

def answer (exception localsAvailable : Bool) := exception && !localsAvailable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 0).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["לְרִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 13).take 4 = ["יָבוֹרוּ", "וְאַל", "תַּשְׂכִּירֵם", "לְגוֹי."] ∧
     (words.drop 23).take 8 = ["וְשָׁרָא", "לֵיהּ", "רִבִּי", "יְהוֹשֻׁעַ", "מְקוֹם", "שֶׁאֵין", "יִשְׂרָאֵל", "מְצוּיִין."]) ∧
    (answer true l ≠ answer false l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e l : Bool) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 27).take 4 = ["מְקוֹם", "שֶׁאֵין", "יִשְׂרָאֵל", "מְצוּיִין."] ∧
     (words.drop 31).take 2 = ["כְּהָדָא", "בְסוּרְיָא."]) ∧
    (answer e l = true ↔ e = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases l <;> decide

end Talmud.VineyardLeasingLocalException
