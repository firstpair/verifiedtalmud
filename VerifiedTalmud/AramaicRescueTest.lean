import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.AramaicRescueTest
open Catalog
set_option autoImplicit false

def rescue (p : Person) (r b s : Prop) := p=«shimon-bar-yochai» ∧ ((r ∧ b → s))

def attribution3 : List String := ["אֵין", "מַצִּילִין", "אוֹתָן", "מִפְּנֵי", "הַדְּלֵיקָה.", "מָאן", "דְּאָמַר.", "מְטַמְּאִין", "אֶת", "הַיָּדַיִם.", "מַצִּילִין", "אוֹתָן", "מִפְּנֵי", "הַדְּלֵיקָה.", "וּמָאן", "דְּאָמַר.", "אֵין", "מְטַמְּאִין", "אֶת", "הַיָּדַיִם.", "אֵין", "מַצִּילִין", "אוֹתָן", "מִפְּנֵי", "הַדְּלֵיקָה.", "הָתִיבוּן.", "הֲרֵי", "עִבְרִי", "שֶׁכְּתָבוֹ", "תַרְגוּם", "הֲרֵי", "אֵינוֹ", "מְטַמֵא", "אֶת", "הַיָּדַיִם", "וּמַצִּילִין", "אוֹתוֹ", "מִפְּנֵי", "הַדְּלֵיקָה.", "מִן", "מַה", "דְתַנִּינָן.", "אַף", "עַל", "פִּי", "שֶׁכְּתוּבִין", "בְּכָל", "לָשׁוֹן", "טְעוּנִין", "גְּנִיזָה.", "הָדָא", "אָמְרָה.", "שֶׁמַּצִּילִין", "אוֹתָן", "מִפְּנֵי", "הַדְּלֵיקָה.", "מַתְנִיתָא", "דְּרִבִּי", "שִׁמְעוֹן.", "דְּרִבִּי", "שִׁמְעוֹן", "אָמַר.", "אֵין", "דָּבָר", "מִשׁוּם", "שְׁבוּת", "שֶׁעוֹמֵד", "בִּפְנֵי", "כִתְבֵי", "הַקּוֹדֶשׁ.", "מַה", "פְלִיגִין.", "תַּמָּן", "מִפְּנֵי", "בִזְיוֹנָן.", "בְּרַם", "הָכָא", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁמַּצִּילִין", "אוֹתָן", "מִפְּנֵי", "הַדְּלֵיקָה.", "לְמִי", "נִצְרְכָה.", "לְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "אַף", "עַל", "גַּב", "דְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אָמַר.", "אַף", "בַּסְּפָרִים", "לֹא", "הִתִּירוּ", "שֶׁיִּכָּתְבוּ", "אֶלָּא", "יְוָונִית.", "מוֹדֵי", "הוּא", "הָכָא", "שֶׁמַּצִּילִין", "אוֹתָן", "מִפְּנֵי", "הַדְּלֵיקָה.", "מַעֲשֶׂה", "בְרַבָּן", "גַּמְלִיאֵל", "שֶׁהָיָה", "עוֹמֵד", "עַל", "הַבַּנָּיִין", "בְּהַר", "הַבַּיִת.", "וְהֵבִיאוּ", "לוֹ", "סֵפֶר", "אִיּוֹב", "כָּתוּב", "תַּרְגוּם.", "וְאָמַר", "לַבַּנַּאי", "וּגְנָזוֹ", "תַּחַת", "הַנִּדְבָּךְ."]

def participant (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution3.drop 86).take 4 = ["לְרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  if p = «rabban-gamliel» then decide ((attribution3.drop 113).take 2 = ["בְרַבָּן", "גַּמְלִיאֵל"]) else
  if p = «book-of-job» then decide ((attribution3.drop 123).take 2 = ["סֵפֶר", "אִיּוֹב"]) else
  false

theorem counterexample (r b s : Prop) (x : rescue «shimon-bar-yochai» r b s) (a : r ∧ b) (i : Prop) (h : ¬i) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabban-gamliel» = true ∧
     participant «book-of-job» = true) ∧
    (s ∧ ¬(s → i)) := by
  refine ⟨by decide, ?_⟩
  unfold rescue at *
  grind

theorem limits (r b : Prop) : (participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabban-gamliel» = true ∧
     participant «book-of-job» = true) ∧
    ((rescue «shimon-bar-yochai» r b True ∧ rescue «shimon-bar-yochai» r b False) ↔ ¬r ∨ ¬b) := by
  refine ⟨by decide, ?_⟩
  unfold rescue at *
  grind

end Talmud.AramaicRescueTest
