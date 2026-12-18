import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.LiquidPreferred
open Catalog
set_option autoImplicit false

def liquid (p : Person) (f o v : Prop) := p=«rabbi-yirmeyah» ∧ (v ↔ o) ∨ p=«rabbi-yehudah-b-pazi» ∧ (v ↔ o ∧ ¬f)

def attribution10 : List String := ["רִבִּי", "סִימוֹן", "בְּשֵׁם", "רִבִּי", "יוֹשׁוּעַ", "בֶּן", "לֵוִי.", "אוֹתֹוֹ", "כְזַיִת", "שֶׁאָדָם", "יוֹצֵא", "בוֹ", "יְדֵי", "חוֹבָתוֹ", "בַפֶּסַח", "צָרִיךְ", "שֶׁלֹּא", "יְהֵא", "בוֹ", "מַשְׁקִין.", "רִבִּי", "יִרְמְיָה", "אָמַר.", "לְמִצְוָה", "אִיתְאֲמָרַת.", "רִבִּי", "בָּא", "אָמַר.", "לְמִצְוָה", "אִיתְאֲמָרַת.", "רִבִּי", "יוּדְה", "בַּר", "פָּזִי", "אָמַר.", "לְעִיכּוּב", "אִיתְאֲמָרַת.", "מִילְּתֵיהּ", "דְּרִבִּי", "בּוּן", "בַּר", "חִיָיה", "אָמְרָה.", "לְעִיכּוּב", "אִיתְאֲמָרַת.", "הָתִיב", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "וְהָתַנִּינָן.", "חַלּוֹת", "תּוֹדָה.", "אִית", "לָךְ", "מֵימַר.", "חַלּוֹת", "תּוֹדָה", "שֶׁאֵין", "בָּהֶן", "מַשְׁקִין.", "אָמַר", "רִבִּי", "יוֹסֵה.", "תַּמָּן", "רְבִיעִית", "הִיא.", "וּרְבִיעִית", "מִתְחַלֶּקֶת", "לְכַמָּה", "מִינִין.", "וְהַיי", "דָא", "אָמְרָה", "דָא.", "יְכוֹל", "יֵצֵא", "יְדֵי", "חוֹבָתוֹ", "בִרְבִיכָה.", "תַּלְמוּד", "לוֹמַר.", "וּשְׁמַרְתֶּם", "אֶת", "הַמַּצּוֹת.", "מַצָּה", "שֶׁצְּרִיכָה", "שִׁימּוּר.", "יָצָאת", "זוֹ", "שֶׁאֵינָהּ", "צְרִיכָה", "שִׁימּוּר.", "מֵפְּנֵי", "שֶׁאֵינָהּ", "צְרִיכָה", "שִׁימּוּר.", "הָא", "אִם", "הָיְתָה", "צְרִיכָה", "שִׁימּוּר", "יוֹצְאִין", "בָּהּ.", "וְהָא", "תַנֵּי.", "יוֹצְאִין", "בְּמַצָּה", "מְתוּבֶּלֶת", "אַף", "עַל", "פִּי", "שֶׁאֵין", "בָּהּ", "טַעַם", "דָּגָן.", "וְהִיא", "שֶׁיְּהֵא", "רוּבָּהּ", "דָּגָן.", "סָבְרִין", "מֵימַר.", "מְתוּבֶּלֶת", "מַשְׁקִין.", "נֹאמַר.", "מְתוּבֶּלֶת", "שׁומְשְׁמִין.", "מְתוּבֶּלֶת", "אֱגוֹזִים.", "וְהֵידָא", "אָמְרָה", "דָא.", "יָכוֹל", "שֶׁאֵינוֹ", "יוֹצֵא", "בַפֶּסַח", "אֶלָּא", "בְפַת", "(חֲרָרָה)", "[הֻדְרָאָה].", "מְנַיִין", "אֲפִילוּ", "כְּמַצַּת", "שְׁלֹמֹה.", "תַּלְמוּד", "לוֹמַר.", "תֹּאכְלוּ", "מַצּוֹת.", "רִיבָה.", "אִם", "כֵּן", "מַה", "תַלְמוּד", "לוֹמַר.", "לֶחֶם", "עוֹנִי.", "פְּרָט", "לְסוּרְסִין", "וּלְחַלַּת", "הַמַּסְרֵת", "וְלַאֲשִׁישָׁה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((attribution10.drop 0).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution10.drop 3).take 4 = ["רִבִּי", "יוֹשׁוּעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-abba» then decide ((attribution10.drop 25).take 2 = ["רִבִּי", "בָּא"]) else
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution10.drop 45).take 5 = ["הָתִיב", "רִבִּי", "בּוּן", "בַּר", "חִיָיה."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution10.drop 62).take 2 = ["רִבִּי", "יוֹסֵה."]) else
  if p = «king-solomon» then decide ((attribution10.drop 142).take 2 = ["כְּמַצַּת", "שְׁלֹמֹה."]) else
  false

theorem gap (f o : Prop) : (participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «king-solomon» = true) ∧
    ((liquid «rabbi-yirmeyah» f o True ∧ liquid «rabbi-yehudah-b-pazi» f o False) ↔ f ∧ o) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yirmeyah» ≠ «rabbi-yehudah-b-pazi» := by decide
  unfold liquid at *
  grind

theorem infer (f o v : Prop) (x : liquid «rabbi-yehudah-b-pazi» f o v) (h : v) : (participant «rabbi-simon» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabbi-abba» = true ∧
     participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «king-solomon» = true) ∧
    (liquid «rabbi-yirmeyah» f o v ∧ ¬f) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yirmeyah» ≠ «rabbi-yehudah-b-pazi» := by decide
  unfold liquid at *
  grind

end Talmud.LiquidPreferred
