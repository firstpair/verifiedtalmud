import VerifiedTalmud.Catalog
/-! 5:3:2–3. The first flag marks a buyer suspected regarding the Sabbatical year. The second marks a tool used only for forbidden work. A tool with both a forbidden and a permitted use may be sold, and the passage infers the same for an unspecified one. Rabbi Yona answers that wine jars and oil jars are recognizable. A true flag marks recognizable jars. -/
namespace Talmud.CraftsmanToolsInSeventhYear
open Catalog

def paragraph2 : List String := ["הלכה:", "אֵילּוּ", "כֵּלִים", "כו׳.", "אָמַר", "רִבִּי", "יוֹנָה", "כֵּינִי", "מַתְנִיתָא", "אֵילּוּ", "כֵּלִים", "שֶׁאֵין", "הָאוּמָּן", "רַשַּׁאי", "לְמוֹכְרָן", "בַּשְּׁבִיעִית", "לֶחָשׁוּד", "עַל", "הַשְּׁבִיעִית.", "סְתָמָן", "מַהוּ", "מִן", "מַה", "דְּתַנֵּי", "לְאִיסּוּר", "וּלְהֵיתֵר", "מוּתָּר", "הָדָא", "אָמְרָה", "סְתָמָן", "מוּתָּר."]
def paragraph3 : List String := ["הַיוֹצֵר", "מוֹכֵר.", "וְחָשׁ", "לוֹמַר", "שֶׁמָּא", "הֶחֱלִיף.", "אָמַר", "רִבִּי", "יוֹנָה", "נִכָּרוֹת", "הֵן.", "אֵילּוּ", "שֶׁל", "יַיִן", "וְאֵילּוּ", "שֶׁל", "שֶׁמֶן.", "אָמַר", "רִבִּי", "עוּלָּא", "אַדְרָא", "דְּאִילֵּין", "חֲכִימָא", "וְאַדְרָא", "דְּאִילֵּין", "חֲכִימָא."]

def words : List String := paragraph2 ++ paragraph3
abbrev maySell (buyerSuspected forbiddenUseOnly : Bool) := !(buyerSuspected && forbiddenUseOnly)
abbrev exchangeFeared (recognizable : Bool) := !recognizable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 4).take 4 = ["אָמַר", "רִבִּי", "יוֹנָה", "כֵּינִי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 27).take 4 = ["הָדָא", "אָמְרָה", "סְתָמָן", "מוּתָּר."]) ∧
    (maySell s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     (words.drop 42).take 6 = ["אֵילּוּ", "שֶׁל", "יַיִן", "וְאֵילּוּ", "שֶׁל", "שֶׁמֶן."]) ∧
    (exchangeFeared r = false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.CraftsmanToolsInSeventhYear
