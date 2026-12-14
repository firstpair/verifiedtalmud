import VerifiedTalmud.Catalog
/-! 3:1:19. The flags mark that a positive commandment overrides a prohibition and that the priest is commanded to lift his hands. Gedilah reasoned from both; Rebbi Aḥa denied having said it. Rebbi Yose is taken as Rebbi Yose bar Zevida (project convention); Rebbi Aḥa is the catalog entry rav-aha, which holds the Jerusalem Talmud’s Rebbi Aḥa. The flags mark that the priest stands in the synagogue and that he lifts his hands. Standing there without lifting them transgresses a positive commandment. Rebbi Eleazar is taken as Rebbi Eleazar ben Pedat. -/
namespace Talmud.PriestDefilingForTheBlessing
open Catalog

def words : List String := ["מַהוּ", "שֶׁיִּטָּמֵא", "כֹהֵן", "לִנְשִׂיאַת", "כַּפָּיִם.", "[גְּדִילָה]", "אַחֲוֵי", "דְרִבִּי", "אַבָּא", "בַּר", "כֹהֵן", "אָמַר", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "אָחָא", "מִטָּמֵא", "כֹהֵן", "לִנְשִׂיאַת", "כַּפָּיִם.", "שָׁמַע", "רִבִּי", "אָחָא", "וָמַר", "אֲנָא", "לָא", "אֲמָרִית", "לֵיהּ", "כְּלוּם.", "חָזָר", "וְאָמַר", "אוֹ", "דִילְמָא", "לָא", "שָׁמַע", "מִינִּי", "אֶלָּא", "כְיַי", "דָמַר", "רִבִּי", "יוּדָה", "בֶּן", "פָּזִי", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר.", "כָּל", "כֹּהֵן", "שֶׁהוּא", "עוֹמֵד", "בְּבֵית", "הַכְּנֶסֶת", "וְאֵינוֹ", "נוֹשֵׂא", "אֶת", "כַּפָּיו", "עוֹבֵר", "בַּעֲשֵׂה.", "וְסָבַר", "מֵימַר", "שֶׁמִּצְוַת", "עֲשֵׂה", "דוֹחֶה", "לְמִצְוַת", "לֹא", "תַעֲשֶׂה.", "אֲנָא", "לָא", "אֲמָרִית", "לֵיהּ", "כְּלוּם.", "אַיְיתוּנֵיהּ", "וַאֲנָא", "אַלְקוּנֵיהּ."]

abbrev mayDefile (positiveOverrides mustLift : Bool) : Bool := positiveOverrides && mustLift
abbrev transgresses (inSynagogue lifts : Bool) : Bool := inSynagogue && !lifts

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-cohen» then decide ((words.drop 7).take 4 = ["דְרִבִּי", "אַבָּא", "בַּר", "כֹהֵן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 12).take 4 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי", "בְשֵׁם"]) else
  if p = «rav-aha» then decide ((words.drop 15).take 4 = ["בְשֵׁם", "רִבִּי", "אָחָא", "מִטָּמֵא"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 42).take 3 = ["יוּדָה", "בֶּן", "פָּזִי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 45).take 3 = ["בְשֵׁם", "רִבִּי", "אֶלְעָזָר."]) else
  false

theorem textualCase (o m : Bool) :
    (inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 18).take 4 = ["מִטָּמֵא", "כֹהֵן", "לִנְשִׂיאַת", "כַּפָּיִם."]) ∧
    (mayDefile o m = true ↔ o = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

theorem consequence (s l : Bool) :
    (inPassage «rebbi-abba-b-cohen» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 50).take 6 = ["שֶׁהוּא", "עוֹמֵד", "בְּבֵית", "הַכְּנֶסֶת", "וְאֵינוֹ", "נוֹשֵׂא"]) ∧
    (transgresses s l = true ↔ s = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.PriestDefilingForTheBlessing
