import VerifiedTalmud.Catalog
/-! 1:4:7. Dedicated, it is dedicated for its value; made heave, it is not heave, for heave is given only to be eaten. Flags: the colleagues’ view; a dedication rather than heave. The reverse: one does not redeem sancta to feed dogs, but heave takes effect, being pure by Torah law. Rebbi Yose is taken, by the project’s convention for the Amora, as rabbi-yose-b-zevida. -/
namespace Talmud.ColleaguesAndRebbiYoseOnTheFifthHour
open Catalog

def words : List String := ["חֲבֵרַיָּיא", "אָמְרִין.", "חֲמִישִּׁית", "כְּרִבִּי", "יוּדָה", "הִקְדִּישׁוֹ", "מוּקְדָּשׁ.", "עֲשָׂאוֹ", "תְרוּמָה", "אֵינָהּ", "תְּרוּמָה.", "הִקְדִּישׁוֹ", "מוּקְדָּשׁ.", "הֶקְדֵּשׁ", "דָּמִים.", "עֲשָׂאוֹ", "תְרוּמָה", "אֵינָהּ", "תְּרוּמָה.", "שֶׁלֹּא", "נִיתְנָה", "תְרוּמָה", "אֶלָּא", "לַאֲכִילָה", "בִּלְבַד.", "אֲמַר", "לוֹן", "רִבִּי", "יוֹסֵי.", "לָא", "מִסְתַּבְּרָא", "דְלָא", "חִילּוּפִּין.", "הִקְדִּישׁוֹ", "אֵינוֹ", "מוּקְדָּשׁ.", "עֲשָׂאוֹ", "תְרוּמָה", "הֲרֵי", "זוֹ", "תְרוּמָה.", "הִקְדִּישׁוֹ", "אֵינוֹ", "מוּקְדָּשׁ.", "שֶׁאֵין", "פּוֹדִין", "אֶת", "הַקֳּדָשִׁים", "לְהַאֲכִילָן", "לִכְלָבִים.", "עֲשָׂאוֹ", "תְרוּמָה", "הֲרֵי", "זוֹ", "תְרוּמָה.", "טְהוֹרָה", "הִיא", "דְּבַר", "תּוֹרָה.", "אַתְּ", "הוּא", "שֶׁגָּזַרְתָּה", "עָלֶיהָ", "שְׂרֵיפָה."]

abbrev takesEffect (colleaguesView isDedication : Bool) := colleaguesView == isDedication

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 2 = ["כְּרִבִּי", "יוּדָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 25).take 4 = ["אֲמַר", "לוֹן", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 3).take 8 = ["כְּרִבִּי", "יוּדָה", "הִקְדִּישׁוֹ", "מוּקְדָּשׁ.", "עֲשָׂאוֹ", "תְרוּמָה", "אֵינָהּ", "תְּרוּמָה."]) ∧
    (takesEffect true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 33).take 8 = ["הִקְדִּישׁוֹ", "אֵינוֹ", "מוּקְדָּשׁ.", "עֲשָׂאוֹ", "תְרוּמָה", "הֲרֵי", "זוֹ", "תְרוּמָה."]) ∧
    (takesEffect false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ColleaguesAndRebbiYoseOnTheFifthHour
