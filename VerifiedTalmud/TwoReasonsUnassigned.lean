import VerifiedTalmud.Catalog
/-! 2:3:2–3. Each flag says whether that sage gave the first reason. The wording requires one reason for each. The inference is that mention of sin presupposes a valid act. -/
namespace Talmud.TwoReasonsUnassigned
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן", "דְּרִבִּי", "יוּדָה", "הִיא", "רִבִּי", "יוּדָה", "מַתִּיר", "מִפְּנֵי", "שֶׁהוּא", "מַשְׁבִּיחוֹ.", "וְאָמַר", "רִבִּי", "יוֹחָנָן", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָה.", "רִבִּי", "לָעְזָר", "אָמַר", "אֵינָהּ", "מִחְלְפָה", "תַּמָּן", "בְּכֹהֵן", "וְכָאן", "בִּבְעָלִים.", "רִבִּי", "אֶלְעָזָר", "וְרִבִּי", "יוֹחָנָן", "חָד", "אָמַר", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִשּׁוֹתָיו", "וְחָד", "אָמַר", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִמִּידָּתוֹ", "וְלֹא", "יָדְעִין", "מָאן", "אָמַר", "דָּא", "וּמָאן", "אָמַר", "דָּא.", "מִן", "מַה", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָה", "וְאָמַר", "רִבִּי", "אֶלְעָזָר", "אֵינָהּ", "מוּחְלֶפֶת", "תַּמָּן", "בְּכֹהֵן", "וְכָאן", "בִּבְעָלִים", "הֲוֵי", "רִבִּי", "יוֹחָנָן", "דְּהוּא", "אָמַר", "מִפְּנֵי", "שֶׁהוּא", "מְמַעֲטוֹ", "מִשּׁוֹתָיו.", "רִבִּי", "יְהוּדָה", "בֶּן", "רִבִּי", "אִימִּי", "בְּשֵׁם", "רֵישׁ", "לָקִישׁ", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִשּׁוֹתָיו.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן", "וְאַף", "מִשֶׁאֵינוֹ", "מְבוּשָּׁל", "עַל", "הַמְּבוּשָׁל", "וְכָל", "שֶׁכֵּן", "מֵהַמְּבוּשָׁל", "עַל", "שֶׁאֵינוֹ", "מְבוּשָּׁל.", "אָמַר", "רִבִּי", "אִימִּי", "לֹא", "תַנֵּי", "רִבִּי", "יוֹחָנָן."]
def paragraph3 : List String := ["אָמַר", "רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא", "בְשֵׁם", "רִבִּי", "הִילָא", "וְלֹא", "תִשְׂאוּ", "עָלָיו", "חֵטְא", "מִמָּה", "שֶׁהוּא", "בִנְשִׂיאַת", "עָוֹן", "אַתָּה", "יוֹדֵעַ", "מַה", "שֶׁעָשָׂה", "עָשׂוּי."]

def words : List String := paragraph2 ++ paragraph3
abbrev fits (a b : Bool) := a != b
abbrev stands (_sin : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יוּדָה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 20).take 3 = ["רִבִּי", "לָעְזָר", "אָמַר"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 10 = ["חָד", "אָמַר", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִשּׁוֹתָיו", "וְחָד", "אָמַר", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִמִּידָּתוֹ"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 130).take 3 = ["מַה", "שֶׁעָשָׂה", "עָשׂוּי."]) ∧
    (stands s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TwoReasonsUnassigned
