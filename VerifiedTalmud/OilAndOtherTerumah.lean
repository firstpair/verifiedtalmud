import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:1:3. Against the restricted reading about bread and oil, the first report from Rabbi Yoḥanan extends the rule exactly to the remaining category. The later statement of agreement about oil is consistent with both opening readings. Agreement on oil does not imply agreement on the other products. -/
namespace Talmud.OilAndOtherTerumah
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן", "מַדְלִיקִין", "בְּפַת", "וּבְשֶׁמֶן", "שֶׁל", "תְּרוּמָה.", "חִזְקִיָּה", "אָמַר", "לֹא", "שָׁנוּ", "אֶלָּא", "פַּת", "וְשֶׁמֶן", "הָא", "שְׁאָר", "כָּל", "הַדְּבָרִים", "לֹא.", "רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא", "שַׁנְיָיה", "הִיא", "פַת", "הוּא", "שֶׁמֶן", "הוּא", "שְׁאָר", "כָּל", "הַדְּבָרִים.", "רִבִּי", "יוּדָן", "קַפּוֹדָּקִיָיא", "בָּעֵי", "חִיטִּין", "כְּפַת", "זֵיתִין", "כְּשֶׁמֶן.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "הַמַּדְלִיק", "בְּפַת", "וְשֶׁמֶן", "שֶׁל", "תְּרוּמָה", "יִשְׂרְפוּ", "עַצְמוֹתָיו.", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בָּעֵא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן", "מָהוּ", "לְהַדְלִיק.", "אָמַר", "לֵיהּ", "אַדְלִיק", "וּמַה", "דִנְפִיל", "לְשִׁבְטָךְ", "נְפִיל", "לָךְ.", "הַכֹּל", "מוֹדִין", "בְּשֶׁמֶן", "שֶׁהוּא", "מוּתָּר.", "דְּאָמַר", "רִבִּי", "בָּא", "בַּר", "חִיָיה", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "לְךָ", "נְתַתִּיו", "לְמָשְׁחָה.", "לְמָשְׁחָה", "לִגְדוּלָה.", "לְמָשְׁחָה", "לְסִיכָה.", "לְמָשְׁחָה", "לְהַדְלָקָה."]

inductive Item where | bread | oil | other deriving DecidableEq
def narrow (i : Item) := decide (i ≠ .other)
def broad (_i : Item) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 7).take 2 = ["חִזְקִיָּה", "אָמַר"]) else
  if p = «rebbi-yudan-from-kappadokia» then decide ((words.drop 32).take 3 = ["רִבִּי", "יוּדָן", "קַפּוֹדָּקִיָיא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 40).take 5 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "בְּשֵׁם"]) else
  if p = «rabbi-abba-b-r-hiyya-b-abba» then decide ((words.drop 78).take 4 = ["רִבִּי", "בָּא", "בַּר", "חִיָיה"]) else
  false

theorem textualCase (i : Item) :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «rebbi-yudan-from-kappadokia» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-abba-b-r-hiyya-b-abba» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 9).take 10 = ["לֹא", "שָׁנוּ", "אֶלָּא", "פַּת", "וְשֶׁמֶן", "הָא", "שְׁאָר", "כָּל", "הַדְּבָרִים", "לֹא."] ∧
     (words.drop 19).take 13 = ["רִבִּי", "יוֹחָנָן", "אָמַר", "לֹא", "שַׁנְיָיה", "הִיא", "פַת", "הוּא", "שֶׁמֶן", "הוּא", "שְׁאָר", "כָּל", "הַדְּבָרִים."]) ∧
    (narrow i ≠ broad i ↔ i = .other)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (participant «hizkiyah-b-hiyya» = true ∧
     participant «rebbi-yudan-from-kappadokia» = true ∧
     participant «rabbi-shmuel-b-nahmani» = true ∧
     participant «rabbi-abba-b-r-hiyya-b-abba» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 72).take 5 = ["הַכֹּל", "מוֹדִין", "בְּשֶׁמֶן", "שֶׁהוּא", "מוּתָּר."] ∧
     (words.drop 25).take 7 = ["פַת", "הוּא", "שֶׁמֶן", "הוּא", "שְׁאָר", "כָּל", "הַדְּבָרִים."]) ∧
    (narrow .oil = broad .oil ∧ ¬ (∀ i, narrow i = broad i))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  refine ⟨rfl, ?_⟩
  intro h
  have bad := h .other
  contradiction

end Talmud.OilAndOtherTerumah
