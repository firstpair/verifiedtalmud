import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:5:9. The flags mark that the head of the town died and that the spies passed through it. While the town was busy with his death they passed unnoticed; the deaths were a kindness to them. The flags mark reading ממנו as “than Him” and that the spies said it. On that reading they spoke words against Heaven. -/
namespace Talmud.SpiesPassedWhileTheTownMourned
open Catalog

def words : List String := ["אֲמַר", "לוֹן.", "אֲפִילוּ", "כֵן", "מַה", "חֲמִיתוֹן.", "אָמְרוּן", "לֵיהּ.", "אֶרֶץ", "אוֹכֶלֶת", "יוֹשְׁבֶיהָ", "הִיא.", "כָּל", "קֵירְוָוא", "דַהֲוִינָן", "עָלִין", "תַּמָּן", "הֲוִינָן", "מַשְׁכַּחִין", "מֵתִין.", "אָמַר", "לָהֶן", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא.", "בַּטּוֹבָה", "שֶׁעָשִׂיתִי", "לָכֶם", "אָמַרְתֶּם", "אֶרֶץ", "אוֹכֶלֶת", "יוֹשְׁבֶיהָ", "הִיא.", "כָּל", "קִירְיָיה", "דַהֲווֹן", "עָלֵין", "בָּהּ", "הֲוָה", "טָב", "קַרְתָּא", "מַיִית.", "עַד", "דַּהֲווֹן", "מִיטַפְּלִין", "בֵּיהּ", "הֲווֹן", "מְיַילְּלִין", "קַרְתָּא", "וְנַפְקִין", "לוֹן", "וּבַר", "נַשׁ", "לָא", "יְדַע", "בְּהוֹן.", "וְלֹא", "עוֹד", "אֶלָּא", "דְאַמַרְתוֹן", "וַנְּהִי", "בְעֵינֵינוּ", "כַּחֲגָבִים", "וְכֵן", "הָיִינוּ", "בְּעֵינֵיהֶם.", "יָדְעִין", "הֲוִיתוֹן", "מַה", "דַהֲוִינָא", "עֲבַד", "לְכוֹן", "בְּאַפֵּיהוֹן.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "דִּיבְּרוּ", "[דְבָרִים]", "כְּלַפֵּי", "לְמַעֲלָן.", "כִּי", "חָזָק", "הוּא", "מִמֶּנּוּ.", "אָמְרוּ.", "כִּבְיָכוֹל", "אֶפִילוּ", "לָא", "יְכִיל", "לְהוֹן.", "רִבִּי", "לֵוִי", "בְשֵׁם", "רִבִּי", "חָמָא", "בַּר", "חֲנִינָה.", "לְקוֹל", "הֲמוּלָּה", "גְדוֹלָה.", "לְקוֹל", "(הַמִּילַּה)", "[הֲמוּלָה]", "הַגְּדוֹלָה", "שֶׁאָמַרְתֶּם.", "הִצִּית", "אֵשׁ", "עָלֶיהָ", "וְרָעוּ", "דָּלִיּוֹתָיו."]

abbrev unnoticed (headDied passedThrough : Bool) : Bool := headDied && passedThrough
abbrev againstAbove (readsThanHim spiesSaidIt : Bool) : Bool := readsThanHim && spiesSaidIt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 74).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 92).take 2 = ["רִבִּי", "לֵוִי"]) else
  if p = «rabbi-hama-b-r-hanina» then decide ((words.drop 95).take 4 = ["רִבִּי", "חָמָא", "בַּר", "חֲנִינָה."]) else
  false

theorem textualCase (h p : Bool) :
    (participant «rabbi-levi» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 33).take 9 = ["כָּל", "קִירְיָיה", "דַהֲווֹן", "עָלֵין", "בָּהּ", "הֲוָה", "טָב", "קַרְתָּא", "מַיִית."]) ∧
    (unnoticed h p = true ↔ h = true ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> decide

theorem consequence (r s : Bool) :
    (participant «rabbi-levi» = true ∧
     participant «rabbi-hama-b-r-hanina» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 78).take 4 = ["דִּיבְּרוּ", "[דְבָרִים]", "כְּלַפֵּי", "לְמַעֲלָן."]) ∧
    (againstAbove r s = true ↔ r = true ∧ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.SpiesPassedWhileTheTownMourned
