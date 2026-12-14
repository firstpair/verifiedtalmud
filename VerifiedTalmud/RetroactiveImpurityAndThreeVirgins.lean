import VerifiedTalmud.Catalog
/-! 1:3:1–3. The flag marks Rebbi Meïr’s view, the number the hours before she saw. He makes her impure for the preceding twenty-four hours; the Sages say her time suffices, nothing retroactive. The flags mark ground that was ploughed, ground with a cleft, and the view of Rabban Simeon ben Gamliel, who counts any ground without a cleft as virgin. He is taken as the second of that name. -/
namespace Talmud.RetroactiveImpurityAndThreeVirgins
open Catalog

def paragraph1 : List String := ["משנה:", "אֵי", "זוֹ", "הִיא", "בְּתוּלָה.", "כָּל", "שֶׁלֹּא", "רָאָת", "דָּם", "מִיָּמֶיהָ", "אַף", "עַל", "פִּי", "נְשׂוּאָה.", "מְעוּבֶּרֶת", "מִשֶּׁיִּוָּדַע", "עוּבְרָהּ.", "מֵינִיקָה", "עַד", "שְׁתִּגְמוֹל", "אֶת", "בְּנָהּ.", "נָתְנָה", "בְנָהּ", "לְמֵינִיקָה", "וּגְמָלַתּוּ", "אוֹ", "שֶׁמֵּת", "רִבִּי", "מֵאִיר", "אוֹמֵר", "מְטַמְּאָה", "מֵעֵת", "לְעֵת.", "וַחֲכָמִים", "אוֹמְרִים", "דַּיָיה", "שָׁעָתָהּ."]
def paragraph2 : List String := ["הלכה:", "אֵי", "זֹו", "הִיא", "בְּתוּלָה.", "כָּל", "כו׳.", "כֵּן", "הִיא", "מַתְנִיתָא.", "כֵּל", "שֶׁלֹּא", "רָאָת", "דַּם", "נִידָּה", "מִיָּמֶיהָ", "וְאַף", "עַל", "פִּי", "נְשׂוּאָה.", "בְּתוּלָה", "לְדָמִים", "אָמְרוּ.", "אֲבָל", "לֹא", "בְּתוּלָה", "לִבְתוּלִים.", "פְּעָמִים", "שֶׁהִיא", "בְּתוּלָה", "לְדָמִים", "וְאֵינָהּ", "בְּתוּלָה", "לִבְתוּלִים.", "פְּעָמִים", "שֶׁהִיא", "בְּתוּלָה", "לִבְתוּלִים", "וְאֵינָהּ", "בְּתוּלָה", "לְדָמִים.", "בְּתוּלָה", "לְדָמִים", "בְּשֶׁרָאָת", "וְאַחַר", "כָּךְ", "נִישֵּׂאת.", "בְּתוּלָה", "לִבְתוּלִים", "בְּשֶׁנִּישֵּׂאת", "וְאַחַר", "כָּךְ", "רָאָת."]
def paragraph3 : List String := ["תַּנֵּי.", "שָׁלֹשׁ", "בְּתוּלוֹת", "הֵן.", "בְּתוּלַת", "אָדָם", "בְּתוּלַת", "שִׁקְמָה", "וּבְתוּלַת", "הָאָרֶץ.", "בְּתוּלַת", "אָדָם", "כָּל", "שֶׁלֹּא", "נִבְעֲלָה", "מִיָּמֶיהָ.", "בְּתוּלַת", "שִׁקְמָה", "כָּל", "שֶׁלֹּא", "נִקְצְצָה", "מִיָּמֶיהָ.", "בְּתוּלַת", "הָאָרֶץ", "כָּל", "שֶׁלֹּא", "נֶחֶרַץ", "בָּהּ", "מִיָּמֶיהָ.", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר.", "כָּל", "שֶׁאֵין", "בָּהּ", "חֶרֶץ."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev impureBefore (meirView : Bool) (hours : Nat) : Nat := if meirView then hours else 0
abbrev virginSoil (ploughed cracked rsbgView : Bool) : Bool := if rsbgView then !cracked else !ploughed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 28).take 2 = ["רִבִּי", "מֵאִיר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 120).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 28).take 6 = ["רִבִּי", "מֵאִיר", "אוֹמֵר", "מְטַמְּאָה", "מֵעֵת", "לְעֵת."]) ∧
    (impureBefore true 24 = 24 ∧ impureBefore false h = 0) := by
  refine ⟨by decide, ?_⟩
  simp [impureBefore]

theorem consequence (p c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 113).take 7 = ["בְּתוּלַת", "הָאָרֶץ", "כָּל", "שֶׁלֹּא", "נֶחֶרַץ", "בָּהּ", "מִיָּמֶיהָ."]) ∧
    (virginSoil p false true = true ∧ virginSoil false c false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> decide

end Talmud.RetroactiveImpurityAndThreeVirgins
