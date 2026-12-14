import VerifiedTalmud.Catalog
/-! 3:4:1–2. The first flag marks writing for oneself, the second Rebbi Jehudah’s view; the first tanna forbids it altogether. Rebbi Jehudah is the Tanna Rabbi Yehuda bar Il’ai. The first flag marks work to be done during the holiday, the second accepting it on the holiday. Accepting work to be done after the holiday is allowed. -/
namespace Talmud.TefillinForHimselfAndContractsAfterTheHoliday
open Catalog

def paragraph1 : List String := ["משנה:", "אֵין", "כּוֹתְבִין", "שְׁטָרֵי", "חוֹב", "בַּמּוֹעֵד.", "אִם", "אֵינוֹ", "מַאֲמִינוֹ", "אוֹ", "שֶׁאֵין", "לוֹ", "מַה", "יֹּאכַל", "הֲרֵי", "זֶה", "יִכְתּוֹב.", "אֵין", "כּוֹתְבִין", "סְפָרִים", "תְּפִילִּין", "וּמְזוּזוֹת", "בַּמּוֹעֵד", "וְאֵין", "מַגִּיהִין", "אוֹת", "אַחַת", "אֲפִלּוּ", "בְּסֵפֶר", "הָעֲזָרָה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "כּוֹתֵב", "הוּא", "אָדָם", "תְּפִילִּין", "וּמְזוּזוֹת", "לְעַצְמוֹ", "וְטוֹוֶה", "לְעַצְמוֹ", "תְּכֵלֶת", "לְצִיצִית:"]
def paragraph2 : List String := ["הלכה:", "אֵין", "כּוֹתְבִין", "שִׁטְרֵי", "אָרִסִיוּת", "וְקַבְּלָנוּת", "בַּמּוֹעֲד.", "הַשָּׁם", "שָׁם", "כְּדַרְכּוֹ.", "וּבִלְבַד", "שֶׁלֹּא", "יִמּוֹד", "וְשֶׁלֹּא", "יִשְׁקוֹל", "וְלֹא", "יִמְנֶה.", "וּמְקַבְּלִין", "קִיבּוֹלֶת", "בַּמּוֹעֵד", "לַעֲשֹוֹתָהּ", "לְאַחַר", "הַמּוֹעֵד.", "וְאֵין", "מְקַבְּלִין", "קִיבּוֹלֶת", "בַּמּוֹעֵד", "לַעֲשׂוֹתָהּ", "בְּתוֹךְ", "הַמּוֹעֵד.", "הַשָּׁם", "שָׁם", "כְּדַרְכּוֹ", "וּבִלְבַד", "שֶׁלֹּא", "יִמּוֹד", "וְשֶׁלֹּא", "יִשְׁקוֹל", "וְלֹא", "יִמְנֶה."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayWrite (forHimself yehudaView : Bool) := forHimself && yehudaView
abbrev mayAcceptContract (executeDuring onHoliday : Bool) := !executeDuring || !onHoliday

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 30).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "כּוֹתֵב"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 30).take 9 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "כּוֹתֵב", "הוּא", "אָדָם", "תְּפִילִּין", "וּמְזוּזוֹת", "לְעַצְמוֹ"]) ∧
    (mayWrite f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 60).take 6 = ["וּמְקַבְּלִין", "קִיבּוֹלֶת", "בַּמּוֹעֵד", "לַעֲשֹוֹתָהּ", "לְאַחַר", "הַמּוֹעֵד."]) ∧
    (mayAcceptContract e true = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.TefillinForHimselfAndContractsAfterTheHoliday
