import VerifiedTalmud.Catalog
/-! 2:1:14. The flags mark following Rabbi Eleazar and having dozed. Rabbi Eleazar says he did; Rabbi Yoḥanan says he did not. The Shema is made of separate sections, so a lapse between them is tolerated; Hallel and the Megillah are not. The second flag marks the Shema. -/
namespace Talmud.DozingDuringShema
open Catalog

def words : List String := ["רִבִּי", "אֶלְעָזָר", "סְלִיק", "מְבַקְּרָא", "לְרִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא.", "אָמַר", "לֵיהּ", "בְּגִין", "דַּאֲנָא", "תָּשִׁישׁ", "וַאֲנָא", "קָרֵי", "שְׁמַע", "וּמִתְנַמְנֵם", "נְפִיק", "אֲנָא", "יְדֵי", "חוֹבָתִי.", "אָמַר", "לֵיהּ", "אִין.", "רִבִּי", "יִרְמְיָה", "בָּעָא", "קוֹמוֹי", "רִבִּי", "זְעִירָא", "בְּגִין", "דְּרִבִּי", "אֱלִיעֶזֶר", "יָדַע", "דְּרִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "מְדַקְדֵּק", "בְּמִצְוָותָא", "סַגִּין", "הוֹרֵי", "לֵיהּ", "אוֹ", "בְגִין", "דְּהוּא", "תָשִׁישׁ", "הוֹרֵי", "לֵיהּ.", "אָמַר", "לֵיהּ", "בְּפֵירוּשׁ", "פְּלִיגִין", "רִבִּי", "אֶלְעָזָר", "אָמַר", "יָצָא.", "רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא", "יָצָא.", "מַה", "פְלִיגִין", "בְּקִרְיַת", "שְׁמַע", "מִפְּנֵי", "שֶׁהִיא", "עֲשׂוּיָה", "פְּרָקִים", "פְּרָקִים.", "אֲבָל", "בְּהַלֵּל", "וּבִקְרִיַּאת", "הַמְּגִילָּה", "אוּף", "רִבִּי", "אֶלְעָזָר", "מוֹדֵי."]

abbrev fulfilled (followsEleazar dozed : Bool) := followsEleazar || !dozed
abbrev dozingExcused (followsEleazar isShema : Bool) := followsEleazar && isShema

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["רִבִּי", "אֶלְעָזָר", "סְלִיק"]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 34).take 5 = ["דְּרִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "מְדַקְדֵּק"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 24).take 3 = ["רִבִּי", "יִרְמְיָה", "בָּעָא"]) else
  if p = «rav-zera» then decide ((words.drop 27).take 3 = ["קוֹמוֹי", "רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 57).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 53).take 8 = ["רִבִּי", "אֶלְעָזָר", "אָמַר", "יָצָא.", "רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא"]) ∧
    (fulfilled false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 71).take 7 = ["אֲבָל", "בְּהַלֵּל", "וּבִקְרִיַּאת", "הַמְּגִילָּה", "אוּף", "רִבִּי", "אֶלְעָזָר"]) ∧
    (dozingExcused e false = false ∧ (dozingExcused e true = true ↔ e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.DozingDuringShema
