import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.WeekdayExtension
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 9:3:5.
MODELING: Yohanan’s reported transfer of weekday practice. Compare a reading excepting day three with one that includes it, without giving treatment instructions. -/

def inclusive (p : Person) (weekday : Prop) (sabbath : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (weekday → sabbath)

def limited (weekday : Prop) (third : Prop) (sabbath : Prop) := weekday → ¬third → sabbath

def attribution5 : List String := ["רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר.", "הֲלָכָה", "כְּרִבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה.", "רִבִּי", "אַבִּין", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "טַעֲמָא", "דְּרִבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה.", "וַיְהִי", "בַיּוֹם", "הַשְּׁלִישִׁי", "בִּהְיוֹתָם", "כּוֹאֲבִים.", "בִּהְיוֹתוֹ", "כוֹאֵב", "אֵין", "כָּתוּב", "כָּאן.", "אֶלָּא", "בִּהְיוֹתָם", "כּוֹאֲבִים.", "בְּשָׁעָה", "שֶׁכָּל", "אֵיבָרֵיהֶם", "כּוֹאֲבִים", "עֲלֵיהֶם.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "אָמַר.", "רִבִּי", "אֶלְעָזָר", "וְרִבִּי", "יוֹחָנָן", "מְפַקְּדִין", "לַחַיָיתָא.", "כָּל", "שִׁיקּוּיִין", "דְּאַתּוּן", "עָבְדִין", "בְחוֹלָא", "עָבְדִין", "בְּשׁוּבְתָא.", "לָכֵן", "צְרִיכָה.", "אֲפִילוּ", "בַיּוֹם", "הְשְּׁלִישִׁי", "שֶׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת.", "שְׁמוּאֵל", "אָמַר.", "מִפְּנֵי", "הַסַּכָּנָה.", "רִבִּי", "יוֹסֵה", "בָעֵי.", "אִם", "מִפְּנֵי", "סַכָּנָה", "מְחַמִּין", "לוֹ", "חַמִּין.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְשֵׁם", "רַבָּנִן", "תַּמָּן.", "מְחַמִּין", "לוֹ", "חַמִּין", "בַּשַּׁבָּת.", "וְתַנֵּי", "כֵן.", "מְחַמֵּם", "הוּא", "אָדָם", "לוּנְטִית", "וְנוֹתְנָהּ", "עַל", "גַּבֵּי", "מַכָּה", "בַשַּׁבָּת.", "לֹא", "יִטּוֹל", "אָדָם", "עֲרִיבָה", "מְלֵיאָה", "חַמִּין", "וְיִתְּנֶינָּה", "עַל", "גַּבֵּי", "מֵעָיו", "בַּשַּׁבָּת.", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "אָמַר.", "לֵית", "כָּאן", "אֶלָּא", "מוֹתָּר."]

def participant (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((attribution5.drop 0).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((attribution5.drop 2).take 3 = ["בְשֵׁם", "רִבִּי", "אֶלְעָזָר."]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((attribution5.drop 6).take 4 = ["כְּרִבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה."]) else
  if p = «rabbi-avin-unspecified» then decide ((attribution5.drop 10).take 2 = ["רִבִּי", "אַבִּין"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((attribution5.drop 38).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «shmuel-(amora)» then decide ((attribution5.drop 64).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution5.drop 68).take 3 = ["רִבִּי", "יוֹסֵה", "בָעֵי."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((attribution5.drop 77).take 4 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution5.drop 110).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  false

theorem exceptionalGap (weekday : Prop) (third : Prop) (sabbath : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-avin-unspecified» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (limited weekday third sabbath ∧ ¬inclusive «rabbi-yochanan-b-napacha» weekday sabbath ↔ weekday ∧ third ∧ ¬sabbath) := by
  refine ⟨by decide, ?_⟩
  unfold inclusive limited at *
  grind

theorem transferDirection (weekday : Prop) (sabbath : Prop) : (participant «rabbi-abahu» = true ∧
     participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-elazar-b-azaryah» = true ∧
     participant «rabbi-avin-unspecified» = true ∧
     participant «rabbi-yaakov-b-acha» = true ∧
     participant «shmuel-(amora)» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rebbi-yose-b-rebbu-abun» = true ∧
     participant «rabbi-yehoshua-b-levi» = true) ∧
    (inclusive «rabbi-yochanan-b-napacha» weekday sabbath → ¬sabbath → ¬weekday) := by
  refine ⟨by decide, ?_⟩
  unfold inclusive at *
  grind

end Talmud.WeekdayExtension
