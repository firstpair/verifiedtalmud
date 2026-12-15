import VerifiedTalmud.Catalog
/-! 5:4:2–3. The first flag marks hot water, the second the reason “because it lacks substance”. Cold water is excluded on either reason. Rebbi Yehuda of the cited Mishnah is taken to be Rabbi Yehuda bar Ilai; Rebbi Abba (רבי בא) opens the discussion and Rav Ḥisda is cited for “even logs”. The flags are as before. Hot water: on the reason of substance, hot water has substance and is not excluded; on the reason that water is absorbed in the dough, it stays excluded. -/
namespace Talmud.HotWaterInTheEruv
open Catalog

def paragraph2 : List String := ["הלכה:", "אָמַר", "רִבִּי", "בָּא.", "תְּחוּמִין", "עָשׂוּ", "אוֹתָן", "כְּמִידַּת", "הַדִּין.", "תֵּדַע", "לָךְ", "שֶׁכֵּן.", "תַּמָּן", "אָמְרִין", "בְּשֵׁם", "רַב", "חִסְדָּא", "וְלָא", "יָדְעִין", "אִין", "מִן", "שְׁמוּעָה", "וְאִין", "מִן", "מַתְנִיתָה.", "וְאֲפִילוּ", "עֵצִים.", "וְסָבְרִנָן", "מֵימַר.", "עֵצִים", "אֵין", "בָּהֶן", "מַמָּשׁ."]
def paragraph3 : List String := ["רִבִּי", "יוּדָה", "פּוֹטֵר", "בַּמַּיִם", "מִפְּנֵי", "שֶׁאֵין", "בָּהֶן", "מַמָּשׁ.", "מַה", "נְפַק", "מִבֵּינֵיהוֹן.", "חַמִּים.", "מָאן", "דְּאָמַר.", "מִפְּנֵי", "שֶׁאֵין", "בָּהֶן", "מַמָּשׁ.", "הֲרֵי", "יֵשׁ", "בָּהֶן", "מַמָּשׁ.", "מָאן", "דְּאָמַר.", "מִפְּנֵי", "שֶׁהֵן", "נִבְלְעִין", "בָּעִיסָּה.", "הֲרֵי", "אֵינָן", "נִבְלְעִין", "בַּתַּבְשִׂיל."]

def words : List String := paragraph2 ++ paragraph3
abbrev exemptByYehuda (hot substanceReason : Bool) : Bool := !(hot && substanceReason)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 1).take 3 = ["אָמַר", "רִבִּי", "בָּא."]) else
  if p = «rav-chisda» then decide ((words.drop 14).take 3 = ["בְּשֵׁם", "רַב", "חִסְדָּא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 3 = ["רִבִּי", "יוּדָה", "פּוֹטֵר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 33).take 8 = ["רִבִּי", "יוּדָה", "פּוֹטֵר", "בַּמַּיִם", "מִפְּנֵי", "שֶׁאֵין", "בָּהֶן", "מַמָּשׁ."]) ∧
    (exemptByYehuda false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 47).take 8 = ["מִפְּנֵי", "שֶׁאֵין", "בָּהֶן", "מַמָּשׁ.", "הֲרֵי", "יֵשׁ", "בָּהֶן", "מַמָּשׁ."]) ∧
    (exemptByYehuda h true = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HotWaterInTheEruv
