import VerifiedTalmud.Catalog
/-! 1:12:1–3. Rabbi Yehuda excludes a white shoe because it still needs a craftsman; the rule is that whatever may be used on the festival may be sent. The passage first asks whether the Mishnah follows Rabbi Eliezer, who declares a shoe on the last pure, and answers that all agree here. Paragraph 3 raises a separate question about curdling milk and is quoted but not modeled. -/
namespace Talmud.SendingShoesOnTheFestival
open Catalog

def paragraph1 : List String := ["משנה:", "מְשַׁלְּחִין", "כֵּלִים", "בֵּין", "תְּפוּרִין", "בֵּין", "שֶׁאֵינָן", "תְּפוּרִין.", "אַף", "עַל", "פִּי", "שֶׁאֵין", "לְצוֹרֶךְ", "הַמּוֹעֵד.", "אֲבָל", "לֹא", "סַנְדָּל", "מְסוּמָּר", "וְלֹא", "מִנְעָל", "שֶׁאֵינוֹ", "תָפוּר.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַף", "לֹא", "מִנְעָל", "לָבָן", "מִפְּנֵי", "שֶׁצָּרִיךְ", "אוּמָּן.", "זֶה", "הַכְּלָל", "כָּל", "שֶׁנֵּאוֹתִין", "בּוֹ", "בְיוֹם", "טוֹב", "מְשַׁלְּחִין", "אוֹתוֹ:"]
def paragraph2 : List String := ["הלכה:", "כֵּינִי", "מַתְנִיתָה.", "מִפְּנֵי", "שֶׁהוּא", "צָרִיךְ", "בֵּיצַת", "אוּמָּן.", "מַתְנִיתָה", "דְּרִבִּי", "לִיעֶזֶר.", "דִּתַנִּינָן", "תַּמָּן.", "מִנְעָל", "עַל", "הָאִמּוּם.", "רִבִּי", "לִיעֶזֶר", "מְטָהֵר", "וַחֲכָמִים", "מְטַמִּין.", "דִּבְרֵי", "הַכֹּל", "הִיא.", "שַׁנְיָיא", "הִיא", "הָכָא.", "שֶׁהוּא", "כְמַכְשִׁיר", "כֶּלִי", "בְיוֹם", "טוֹב.", "תַּנִּי.", "אֵין", "מְפָרִקִין", "אֶת", "הַמִּנְעָל", "מֵעַל", "הָאִימּוּם", "בְּיוֹם", "טוֹב.", "אֲבָל", "מְפָרִקִין", "אֶת", "הַמִּנְעָל", "מִן", "הָאִמּוּם", "בְּחוֹלוֹ", "שֶׁלְמוֹעֵד."]
def paragraph3 : List String := ["מָהוּ", "לְהַעֲמִיד", "חָלָב", "בְּיוֹם", "טוֹב.", "אִם", "אוֹמֵר", "אַתְּ", "כֵּן.", "אַף", "הוּא", "חוֹלֵב", "וּמַעֲמִיד", "מִיּוֹם", "טוֹב", "לַחוֹל."]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev maySend (usableToday needsCraftsman : Bool) := usableToday && !needsCraftsman
abbrev mayRemoveFromLast (festival intermediateDay : Bool) := !festival && intermediateDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 22).take 7 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַף", "לֹא", "מִנְעָל", "לָבָן"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 57).take 3 = ["רִבִּי", "לִיעֶזֶר", "מְטָהֵר"]) else
  false

theorem textualCase (u n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 25).take 7 = ["אַף", "לֹא", "מִנְעָל", "לָבָן", "מִפְּנֵי", "שֶׁצָּרִיךְ", "אוּמָּן."] ∧
     (words.drop 32).take 9 = ["זֶה", "הַכְּלָל", "כָּל", "שֶׁנֵּאוֹתִין", "בּוֹ", "בְיוֹם", "טוֹב", "מְשַׁלְּחִין", "אוֹתוֹ:"]) ∧
    (maySend u n = true ↔ u = true ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases n <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 74).take 8 = ["אֵין", "מְפָרִקִין", "אֶת", "הַמִּנְעָל", "מֵעַל", "הָאִימּוּם", "בְּיוֹם", "טוֹב."] ∧
     (words.drop 82).take 8 = ["אֲבָל", "מְפָרִקִין", "אֶת", "הַמִּנְעָל", "מִן", "הָאִמּוּם", "בְּחוֹלוֹ", "שֶׁלְמוֹעֵד."] ∧
     (words.drop 90).take 5 = ["מָהוּ", "לְהַעֲמִיד", "חָלָב", "בְּיוֹם", "טוֹב."]) ∧
    (mayRemoveFromLast true i = false ∧ mayRemoveFromLast false true = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SendingShoesOnTheFestival
