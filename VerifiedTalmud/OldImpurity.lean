import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.OldImpurity
open Catalog
set_option autoImplicit false

def answer (p : Person) (t w c : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (t<w ∧ t<c ∧ c<w)

def attribution2 : List String := ["הלכה:", "שְׁנֵי", "נְזִירִין", "שֶׁאָמַר", "לָהֶן", "אֶחָד", "כול׳.", "וְלֹא", "סוֹף", "דָּבָר", "כְּשֶׁאָמַר", "לָהֶן", "אֶחָד.", "רָאִיתִי", "אֶת", "אֶחָד", "מִכֶּם", "שֶׁנִּיטְמָא", "וְאֵינִי", "יוֹדֵעַ", "אֵי", "זֶה", "מִכֶּם.", "אֶלָּא", "אֲפִילוּ", "אָמַר", "לָהֶם.", "רָאִיתִי", "אֶחָד", "מִכֶּם", "שֶׁנָּזַר", "וְאֵינִי", "יוֹדֵעַ", "אֵי", "זֶה", "מִכֶּם.", "שְׁנֵיהֶן", "נוֹהֲגִין", "נְזִירוּת", "עַל", "פִּיו.", "בְּשֶׁאֵינָן", "מַכְחִישִׁין", "אוֹתוֹ.", "אֲבָל", "אִם", "מַכְחִישִׁין", "אוֹתוֹ", "לֹא", "בְדָא.", "הָיוּ", "שְׁנֵיהֶם", "מַכְחִישִׁין.", "יָיבֹא", "כְהָדָא.", "עֵד", "אוֹמֵר.", "נִיטְמָא.", "וְהוּא", "אוֹמֵר.", "לֹא", "נִיטְמֵאתִי.", "טָהוֹר.", "שְׁנַיִם", "אוֹמְרִים.", "נִיטְמֵאתָ.", "וְהוּא", "אוֹמֵר.", "לֹא", "נִיטְמֵאתִי.", "שְׁנֵיהֶן", "נֶאֱמָנִין", "מִמֶּנּוּ.", "דִּבְרֵי", "רִבִּי", "מֵאִיר.", "וַחֲכָמִים", "אוֹמְרִים.", "הוּא", "נֶאֱמָן", "עַל", "יְדֵי", "עַצְמוֹ.", "רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "כֵּינִי", "מַתְנִיתָא.", "רִבִּי", "מֵאִיר", "מְטַמֵּא.", "רִבִּי", "יְהוּדָה", "וַחֲכָמִים", "מְטָהֲרִין.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "כֵּינִי", "מַתְנִיתָא.", "רִבִּי", "מֵאִיר", "מְטַמֵּא", "וְרִבִּי", "יְהוּדָה", "מְטָהֵר.", "מִילֵּיהוֹן", "דְּרַבָּנִין", "מְסַיְיעִין", "לְרִבִּי", "יוֹחָנָן.", "דְּאָמַר", "רִבִּי", "גּוּרְיוֹן", "בְּשֵׁם", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "לֹא", "אָמַר", "רִבִּי", "יוּדָה", "אֶלָּא", "בְטוּמְאָה", "יְשָׁנָה.", "שֶׁיָּכוֹל", "לוֹמַר.", "נִטְמֵאתִי", "וְטִהַרְתִּי.", "וְתַנֵּי.", "כֵּן", "הַדָּבָר", "עַל", "אֲכִילַת", "חֵלֶב.", "הוּא", "הַדָּבָר", "עַל", "בִּיאַת", "הַמִּקְדַּשׁ.", "וְיוֹדוּן", "לֵיהּ", "בְּטוּמְאָה.", "מִפְּנֵי", "טוּמְאַת", "נָזִיר.", "שֶׁאֵין", "אוֹמְרִים", "לוֹ.", "אֵיכָן", "הוּא", "קָרְבְּנָךְ", "שֶׁהֵבֵאתָ.", "וְיוֹדוּן", "לֵיהּ", "בִּתְרוּמָה.", "עַד", "כָּאן", "קַשִּׁי", "רִבִּי", "חֲנִינָה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((attribution2.drop 73).take 3 = ["דִּבְרֵי", "רִבִּי", "מֵאִיר."]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution2.drop 83).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «rav» then decide ((attribution2.drop 85).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution2.drop 96).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-gorion» then decide ((attribution2.drop 113).take 2 = ["רִבִּי", "גּוּרְיוֹן"]) else
  if p = «rabbi-yose-b-chanina» then decide ((attribution2.drop 116).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  if p = «rabbi-chanina-b-chama» then decide ((attribution2.drop 161).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  false

theorem old (t w c : Nat) (x : answer «rabbi-yehudah-b-ilai» t w c) : (participant «rabbi-meir» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-gorion» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    (t+2≤w ∧ ¬ answer «rabbi-yehudah-b-ilai» w t c) := by
  refine ⟨by decide, ?_⟩
  unfold answer at *
  grind

theorem available (t w : Nat) : (participant «rabbi-meir» = true ∧
     participant «rav-yehudah-b-yechezkel» = true ∧
     participant «rav» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rebbi-gorion» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «rabbi-chanina-b-chama» = true) ∧
    ((∃ c, answer «rabbi-yehudah-b-ilai» t w c) ↔ t+2≤w) := by
  refine ⟨by decide, ?_⟩
  unfold answer at *
  constructor
  · grind
  · intro h
    exact ⟨t+1, by grind⟩

end Talmud.OldImpurity
