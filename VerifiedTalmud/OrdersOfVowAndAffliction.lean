import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:2:12. Rabbi Zeira’s first alternative and Rabbi Yirmeya’s conclusion both locate the dispute between Rabbi Yoḥanan and Reish Lakish in the case of a vow made after the affliction. For the opposite order the text changes the common ruling from prohibition to permission. The positive and negative conclusions both occur in the individual rulings and again at the ends of the competing shared rulings. The final word agrees with the permissive reading. -/
namespace Talmud.OrdersOfVowAndAffliction
open Catalog

def words : List String := ["שְׂעָרוֹ", "מָהוּ.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא.", "אִיתְפַּלְּגוֹן", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "שְׂעָרוֹ", "אָסוּר.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "שְׂעָרוֹ", "מוּתָּר.", "רִבִּי", "זְעִירָה", "בָּעֵי.", "בִּמְצוֹרָע", "שֶׁנָּזַר", "פְּלִיגִין.", "אוֹ", "בְנָזִיר", "שֶׁנִּצְטָרֵעַ", "פְּלִיגִין.", "אִין", "תֵּימַר.", "בִּמְצוֹרָע", "שֶׁנָּזַר", "פְּלִיגִין.", "הָא", "בְנָזִיר", "שֶׁנִּצְטָרֵעַ", "דִּבְרֵי", "הַכֹּל", "הוּא", "אָסוּר.", "אִין", "תֵּימַר.", "בְּנָזִיר", "שֶׁנִּצְטָרֵעַ", "פְּלִיגִין.", "הָא", "בִמְצוֹרָע", "שֶׁנָּזַר", "דִּבְרֵי", "הַכֹּל", "מוּתָּר.", "רִבִּי", "יִרְמְיָה", "פְּשִׁיטָא", "לֵיהּ", "בִּמְצוֹרָע", "שֶׁנָּזַר", "פְּלִיגִין.", "הָא", "בְנָזִיר", "שֶׁנִּצְטָרֵעַ", "דִּבְרֵי", "הַכֹּל", "מוּתָּר."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 18).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rav-zera» then decide ((words.drop 25).take 2 = ["רִבִּי", "זְעִירָה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 58).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 2).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא."]) else
  false

theorem textualCase  :
    (participant «rabbi-yaakov-b-acha» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 35).take 12 = ["אִין", "תֵּימַר.", "בִּמְצוֹרָע", "שֶׁנָּזַר", "פְּלִיגִין.", "הָא", "בְנָזִיר", "שֶׁנִּצְטָרֵעַ", "דִּבְרֵי", "הַכֹּל", "הוּא", "אָסוּר."] ∧
     (words.drop 58).take 13 = ["רִבִּי", "יִרְמְיָה", "פְּשִׁיטָא", "לֵיהּ", "בִּמְצוֹרָע", "שֶׁנָּזַר", "פְּלִיגִין.", "הָא", "בְנָזִיר", "שֶׁנִּצְטָרֵעַ", "דִּבְרֵי", "הַכֹּל", "מוּתָּר."]) ∧
    (words[46]? = words[17]? ∧ words[70]? = words[57]? ∧ words[46]? ≠ words[70]?)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yaakov-b-acha» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 13).take 5 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "שְׂעָרוֹ", "אָסוּר."] ∧
     (words.drop 18).take 7 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "שְׂעָרוֹ", "מוּתָּר."] ∧
     (words.drop 40).take 7 = ["הָא", "בְנָזִיר", "שֶׁנִּצְטָרֵעַ", "דִּבְרֵי", "הַכֹּל", "הוּא", "אָסוּר."] ∧
     (words.drop 65).take 6 = ["הָא", "בְנָזִיר", "שֶׁנִּצְטָרֵעַ", "דִּבְרֵי", "הַכֹּל", "מוּתָּר."]) ∧
    (words.count "אָסוּר." = 2 ∧ words.count "מוּתָּר." + words.count "מוּתָּר." = 3 ∧ words.getLast? = some "מוּתָּר.")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OrdersOfVowAndAffliction
