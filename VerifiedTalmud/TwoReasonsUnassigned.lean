import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 2:3:2–3. Each flag says whether that sage gave the first reason. The wording requires one reason for each. The inference is that mention of sin presupposes a valid act. -/
namespace Talmud.TwoReasonsUnassigned
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "יוֹחָנָן", "דְּרִבִּי", "יוּדָה", "הִיא", "רִבִּי", "יוּדָה", "מַתִּיר", "מִפְּנֵי", "שֶׁהוּא", "מַשְׁבִּיחוֹ.", "וְאָמַר", "רִבִּי", "יוֹחָנָן", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָה.", "רִבִּי", "לָעְזָר", "אָמַר", "אֵינָהּ", "מִחְלְפָה", "תַּמָּן", "בְּכֹהֵן", "וְכָאן", "בִּבְעָלִים.", "רִבִּי", "אֶלְעָזָר", "וְרִבִּי", "יוֹחָנָן", "חָד", "אָמַר", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִשּׁוֹתָיו", "וְחָד", "אָמַר", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִמִּידָּתוֹ", "וְלֹא", "יָדְעִין", "מָאן", "אָמַר", "דָּא", "וּמָאן", "אָמַר", "דָּא.", "מִן", "מַה", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "מִחְלְפָא", "שִׁיטָּתֵיהּ", "דְּרִבִּי", "יוּדָה", "וְאָמַר", "רִבִּי", "אֶלְעָזָר", "אֵינָהּ", "מוּחְלֶפֶת", "תַּמָּן", "בְּכֹהֵן", "וְכָאן", "בִּבְעָלִים", "הֲוֵי", "רִבִּי", "יוֹחָנָן", "דְּהוּא", "אָמַר", "מִפְּנֵי", "שֶׁהוּא", "מְמַעֲטוֹ", "מִשּׁוֹתָיו.", "רִבִּי", "יְהוּדָה", "בֶּן", "רִבִּי", "אִימִּי", "בְּשֵׁם", "רֵישׁ", "לָקִישׁ", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִשּׁוֹתָיו.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן", "וְאַף", "מִשֶׁאֵינוֹ", "מְבוּשָּׁל", "עַל", "הַמְּבוּשָׁל", "וְכָל", "שֶׁכֵּן", "מֵהַמְּבוּשָׁל", "עַל", "שֶׁאֵינוֹ", "מְבוּשָּׁל.", "אָמַר", "רִבִּי", "אִימִּי", "לֹא", "תַנֵּי", "רִבִּי", "יוֹחָנָן."]
def paragraph3 : List String := ["אָמַר", "רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא", "בְשֵׁם", "רִבִּי", "הִילָא", "וְלֹא", "תִשְׂאוּ", "עָלָיו", "חֵטְא", "מִמָּה", "שֶׁהוּא", "בִנְשִׂיאַת", "עָוֹן", "אַתָּה", "יוֹדֵעַ", "מַה", "שֶׁעָשָׂה", "עָשׂוּי."]

def words : List String := paragraph2 ++ paragraph3
abbrev fits (a b : Bool) := a != b
def premise (liable effective : Prop) := ¬effective → ¬liable

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 1 = ["יוֹחָנָן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 5).take 1 = ["יוּדָה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 20).take 3 = ["רִבִּי", "לָעְזָר", "אָמַר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «judah-son-of-immi-terumot» then decide ((paragraph2.drop 78).take 5 = ["רִבִּי", "יְהוּדָה", "בֶּן", "רִבִּי", "אִימִּי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((paragraph2.drop 83).take 3 = ["בְּשֵׁם", "רֵישׁ", "לָקִישׁ"]) else
  if p = «rabbi-ammi» then decide ((paragraph2.drop 105).take 3 = ["אָמַר", "רִבִּי", "אִימִּי"]) else
  if p = «rebbi-abbin-b-cahana» then decide ((paragraph3.drop 1).take 4 = ["רִבִּי", "בּוּן", "בַּר", "כַּהֲנָא"]) else
  if p = «rabbi-ila-jerusalem» then decide ((paragraph3.drop 6).take 2 = ["רִבִּי", "הִילָא"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «judah-son-of-immi-terumot» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-ammi» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 33).take 10 = ["חָד", "אָמַר", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִשּׁוֹתָיו", "וְחָד", "אָמַר", "מִפְּנֵי", "שֶׁמְּמַעֲטוֹ", "מִמִּידָּתוֹ"]) ∧
    (fits a b = true ↔ (a = true ∧ b = false) ∨ (a = false ∧ b = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (liable : Prop) :
    (participant «rebbi-abbin-b-cahana» = true ∧
     participant «rabbi-ila-jerusalem» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 130).take 3 = ["מַה", "שֶׁעָשָׂה", "עָשׂוּי."]) ∧
    ((∀ effective : Prop, premise liable effective → effective) ↔ liable)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  constructor
  · intro h
    exact h liable (fun hno => hno)
  · intro h effective rule
    exact Classical.byContradiction (fun hn => rule hn h)

end Talmud.TwoReasonsUnassigned
