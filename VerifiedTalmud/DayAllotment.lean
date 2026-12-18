import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.DayAllotment
open Catalog
set_option autoImplicit false

def division (p : Person) (l d : Prop) := (p=«rabbi-yochanan-b-napacha» ∨ p=«rabbi-shimon-b-lakish») ∧ ¬(l ∧ d)

def attribution9 : List String := ["אֵין", "מְבָרְכִין", "עַל", "הַנֵּר", "עַד", "שֶׁיְּאוּתוּ", "לְאוֹרוֹ.", "דָּרַשׁ", "רִבִּי", "זְעִירָא", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ", "וַיַּרְאְ", "אֱלֹהִים", "אֶת", "הָאוֹר", "כִּי", "טוֹב", "וְאַחַר", "כַּךְ", "וַיַּבְדֵּל", "אֱלֹהִים", "בֵּין", "הָאוֹר", "וּבֵין", "הַחוֹשֶׁךְ.", "אָמַר", "רִבִּי", "בְּרֶכְיָה", "כַּךְ", "דָּרְשׁוּ", "שְׁנֵי", "גְּדוֹלֵי", "עוֹלָם", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "וַיַּבְדֵּל", "אֱלֹהִים", "אַבְדָּלָה", "וַדַּאי.", "רִבִּי", "יְהוּדָה", "בֵּי", "רִבִּי", "סִימוֹן", "אָמַר", "הִבְדִּילוֹ", "לוֹ.", "וְרַבָּנִין", "אָמְרִין", "הִבְדִּילוֹ", "לַצַּדִּיקִים", "לֶעָתִיד", "לָבוֹא.", "מָשְׁלוּ", "מָשָׁל", "לְמַה", "הַדָּבָר", "דּוֹמֶה", "לְמֶלֶךְ", "שֶׁהָיוּ", "לוֹ", "שְׁנֵי", "אִיסְטְרַטֵיגִין", "זֶה", "אוֹמֵר", "אֲנִי", "מְשַׁמֵּשׁ", "בַּיּוֹם", "וְזֶה", "אוֹמֵר", "אֲנִי", "מְשַׁמֵּשׁ", "בַּיּוֹם.", "קָרָא", "לָרִאשׁוֹן", "וְאָמַר", "לוֹ", "הַיּוֹם", "יְהֵא", "תְחוּמָךְ.", "קָרָא", "לְשֵׁנִי", "וְאָמַר", "לוֹ", "הַלַּיְלָה", "יְהֵא", "תְחוּמָךְ.", "הֲדָא", "הוּא", "דִכְתִיב", "וַיִּקְרָא", "אֱלֹהִים", "לָאוֹר", "יוֹם", "וְגוֹמֵר.", "לָאוֹר", "אָמַר", "לוֹ", "הַיּוֹם", "תְּהֵא", "תְחוּמָךְ", "וְלַחוֹשֶׁךְ", "אָמַר", "לוֹ", "הַלַּיְלָה", "יְהֵא", "תְחוּמָךְ.", "אָמַר", "רִבִּי", "יוֹחָנָן", "הוּא", "שֶׁאָמַר", "לוֹ", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "לְאִיּוֹב", "הֲמִיָּמֶיךָ", "צִוִּיתָ", "בוֹקֶר", "יִדַּעְתָּ", "הַשַּׁחַר", "מְקוֹמוֹ.", "יָדַעְתָּ", "אֵי", "זֶה", "מְקוֹמוֹ", "שֶׁל", "אוֹר", "שֵׁשֶׁת", "יְמֵי", "בְרֵאשִׁית", "אֵיכָן", "נִגְנָז.", "אָמַר", "רִבִּי", "תַנְחוּמָא", "אֲנָא", "אֲמָרִית", "טַעֲמָא", "יוֹצֵר", "אוֹר", "וּבוֹרֵא", "חוֹשֶׁךְ", "עוֹשֶׂה", "שָׁלוֹם", "מִשֶּׁיָּצָא", "עוֹשֶׂה", "שָלוֹם", "בֵּינֵיהֶן."]

def participant (p : Person) : Bool :=
  if p = «rebbi-zera-b-rebbi-abbahu» then decide ((attribution9.drop 8).take 5 = ["רִבִּי", "זְעִירָא", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-berekhyah» then decide ((attribution9.drop 28).take 2 = ["רִבִּי", "בְּרֶכְיָה"]) else
  if p = «rebbi-yehudah-b-rebbi-simon» then decide ((attribution9.drop 45).take 5 = ["רִבִּי", "יְהוּדָה", "בֵּי", "רִבִּי", "סִימוֹן"]) else
  if p = «job-of-uz» then decide ((attribution9.drop 122).take 1 = ["לְאִיּוֹב"]) else
  if p = «book-of-job» then decide ((attribution9.drop 123).take 3 = ["הֲמִיָּמֶיךָ", "צִוִּיתָ", "בוֹקֶר"]) else
  if p = «rabbi-tanhuma-b-abba» then decide ((attribution9.drop 141).take 2 = ["רִבִּי", "תַנְחוּמָא"]) else
  if p = «isaiah» then decide ((attribution9.drop 146).take 4 = ["יוֹצֵר", "אוֹר", "וּבוֹרֵא", "חוֹשֶׁךְ"]) else
  false

theorem exclusive (l d : Prop) (h : division «rabbi-yochanan-b-napacha» l d) (x : l ∨ d) : (participant «rebbi-zera-b-rebbi-abbahu» = true ∧
     participant «rabbi-berekhyah» = true ∧
     participant «rebbi-yehudah-b-rebbi-simon» = true ∧
     participant «job-of-uz» = true ∧
     participant «book-of-job» = true ∧
     participant «rabbi-tanhuma-b-abba» = true ∧
     participant «isaiah» = true) ∧
    ((l ↔ ¬d) ∧ (d ↔ ¬l)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold division at *
  grind

theorem vacancy (l d : Prop) (h : division «rabbi-shimon-b-lakish» l d) : (participant «rebbi-zera-b-rebbi-abbahu» = true ∧
     participant «rabbi-berekhyah» = true ∧
     participant «rebbi-yehudah-b-rebbi-simon» = true ∧
     participant «job-of-uz» = true ∧
     participant «book-of-job» = true ∧
     participant «rabbi-tanhuma-b-abba» = true ∧
     participant «isaiah» = true) ∧
    ((¬(l ↔ ¬d) ↔ ¬l ∧ ¬d) ∧ division «rabbi-shimon-b-lakish» False False) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  unfold division at *
  grind

end Talmud.DayAllotment
