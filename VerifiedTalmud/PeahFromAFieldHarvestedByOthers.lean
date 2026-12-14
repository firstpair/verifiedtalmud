import VerifiedTalmud.Catalog
/-! 2:5:2–3. The first flag marks harvesting done for a Jew and the second that Gentiles did the harvesting. The first flag marks robbers who harvested without intent to destroy and the second his view: peah is given from standing grain and land cannot be robbed. -/
namespace Talmud.PeahFromAFieldHarvestedByOthers
open Catalog

def paragraph2 : List String := ["הלכה:", "מַתְנִיתָא", "בְּשֶׁקְּצָרוּהָ", "לְעַצְמָן", "אֲבָל", "אִם", "קְצָרוּהָ", "לְיִשְׂרָאֵל", "חַיֶיבֶת.", "וְתַנִּי", "כֵן", "אֵין", "שׂוֹכְרִין", "פּוֹעֲלִין", "גּוֹיִם", "מִפְּנֵי", "שֶׁאֵינָן", "בְּקִיאִין", "בְּלֶקֶט."]
def paragraph3 : List String := ["מַתְנִיתָא", "בְּשֶׁקְּצָרוּהָ", "לְאָבְדָהּ.", "אֲבָל", "אִם", "קְצָרוּהָ", "שֶׁלֹּא", "לְאָבְדָהּ", "חַיֶיבֶת.", "אָמַר", "רִבִּי", "הוֹשַׁעְיָא", "בַּר", "שַׁמַּי", "וַאֲפִילוּ", "תֵימָא", "בְּשֶׁקְּצָרוּהָ", "שֶׁלֹּא", "לְאָבְדָהּ", "פְּטוּרָה", "מֵאַחַר", "שֶׁהַפֵּיאָה", "נִיתֶּנֶת", "בִּמְחוּבָּר", "לְקַרְקַע", "וְאֵין", "קַרְקַע", "נִגְזָל."]

def words : List String := paragraph2 ++ paragraph3
abbrev dueGentiles (forJew gentilesHarvested : Bool) := !gentilesHarvested || forJew
abbrev dueRobbers (notToDestroy hoshaiaView : Bool) := notToDestroy && !hoshaiaView

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hoshaia-b-rebbi-shammai» then decide ((words.drop 30).take 3 = ["הוֹשַׁעְיָא", "בַּר", "שַׁמַּי"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rebbi-hoshaia-b-rebbi-shammai» = true ∧
     (words.drop 1).take 8 = ["מַתְנִיתָא", "בְּשֶׁקְּצָרוּהָ", "לְעַצְמָן", "אֲבָל", "אִם", "קְצָרוּהָ", "לְיִשְׂרָאֵל", "חַיֶיבֶת."]) ∧
    (dueGentiles f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (n h : Bool) :
    (inPassage «rebbi-hoshaia-b-rebbi-shammai» = true ∧
     (words.drop 33).take 6 = ["וַאֲפִילוּ", "תֵימָא", "בְּשֶׁקְּצָרוּהָ", "שֶׁלֹּא", "לְאָבְדָהּ", "פְּטוּרָה"]) ∧
    (dueRobbers n h = true ↔ n = true ∧ h = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases h <;> decide

end Talmud.PeahFromAFieldHarvestedByOthers
