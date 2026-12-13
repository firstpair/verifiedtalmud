import VerifiedTalmud.Catalog
/-! 6:3:6. The reversal that prompts Rabban Yoḥanan ben Zakkai’s address requires an evening closure and a change by dawn. Simply finding open doors would not establish it. A change alone permits two directions. The observation that the doors were open in the morning singles out the reported direction. -/
namespace Talmud.TheSanctuaryDoorsAtDawn
open Catalog

def words : List String := ["[תַּנֵּי.]", "אַרְבָּעִים", "שָׁנָה", "עַד", "שֶׁלֹּא", "חָרֵב", "בֵּית", "הַמִּקְדָּשׁ", "הָיָה", "נֵר", "מַעֲרָבִי", "כָּבָה", "וְלָשׁוֹן", "שֶׁלִזְהוֹרִית", "מַאֲדִים", "וְגּוֹרָל", "שֶׁלַּשֵּׁם", "עוֹלֶה", "בַשְּׂמֹאל.", "וְהָיוּ", "נוֹעֲלִין", "דַּלְתּוֹת", "הַהֵיכָל", "מִבָּעֶרֶב", "וּמַשְׁכִּימִין", "וּמוֹצְאִין", "אוֹתָן", "פְּתוּחִין.", "אָמַר", "לוֹ", "רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּיי.", "הֵיכַל.", "לָמָּה", "אַתָּה", "מְבַהֲלֵינוּ.", "יוֹדָעִין", "אָנוּ", "שֶׁסּוֹפָךְ", "לִיחָרֵב.", "שֶׁנֶּאֱמַר", "פְּתַח", "לְבָנוֹן", "דְּלָתֶיךָ", "וְתֹאכַל", "אֵשׁ", "בַּאֲרָזֶיךָ."]

def reversal (closedEvening closedDawn : Bool) := closedEvening && !closedDawn
def unchanged (e d : Bool) := e == d

def inPassage (p : Person) : Bool :=
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 30).take 4 = ["רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּיי."]) else
  false

theorem textualCase (e d : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 19).take 9 = ["וְהָיוּ", "נוֹעֲלִין", "דַּלְתּוֹת", "הַהֵיכָל", "מִבָּעֶרֶב", "וּמַשְׁכִּימִין", "וּמוֹצְאִין", "אוֹתָן", "פְּתוּחִין."] ∧
     (words.drop 34).take 4 = ["הֵיכַל.", "לָמָּה", "אַתָּה", "מְבַהֲלֵינוּ."]) ∧
    (reversal e d = true ↔ e = true ∧ unchanged e d = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

theorem consequence (e d : Bool) :
    (inPassage «rabban-yochanan-b-zakkai» = true ∧
     (words.drop 24).take 4 = ["וּמַשְׁכִּימִין", "וּמוֹצְאִין", "אוֹתָן", "פְּתוּחִין."] ∧
     (words.drop 43).take 6 = ["פְּתַח", "לְבָנוֹן", "דְּלָתֶיךָ", "וְתֹאכַל", "אֵשׁ", "בַּאֲרָזֶיךָ."]) ∧
    ((unchanged e d = false ∧ d = false) ↔ reversal e d = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases d <;> decide

end Talmud.TheSanctuaryDoorsAtDawn
