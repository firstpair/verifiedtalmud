import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 6:1:4. Labor 1 is kindling and labor 2 prostration; view 1 is Rabbi Mana’s. Only something that is an act can teach about the whole class. The Mana link is specific to this argument. Ḥizkiya of the baraita is taken as the son of Rabbi Ḥiyya. Jeremiah says the provision was needed to teach that courts do not sit on the Sabbath. -/
namespace Talmud.FireAndProstrationSingledOut
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "מָנָא.", "הַבְעָרָה", "שֶׁלֹּא", "לְצוֹרֶךְ", "יָצָאת.", "הִשְׁתַּחֲוָיָה", "לְצוֹרֶךְ", "יָצָאת.", "לְלַמֵּד", "עַל", "עַצְמָהּ", "שֶׁאֵינָהּ", "מַעֲשֶׂה.", "וַתְיָיא", "כְהָדָא", "דְתַנֵּי", "חִזְקִיָּה.", "זוֹבֵחַ", "לָאֱלֹהִים", "יָחֳרָם.", "יָצָאת", "זְבִיחָה", "לְלַמֵּד", "עַל", "הַכֹּל.", "הִשְׁתַּחֲוָיָה", "לְלַמֵּד", "עַל", "עַצְמָהּ", "שֶׁאֵינָהּ", "מַעֲשֶׂה.", "אוֹ", "חָלָף.", "דָּבָר", "שֶׁהוּא", "מַעֲשֶׂה", "מְלַמֵּד.", "דָּבָר", "שֶׁאֵינוֹ", "מַעֲשֶׂה", "אֵינוֹ", "מְלַמֵּד.", "אָמַר", "רִבִּי", "יִרְמְיָה.", "הַבְעָרָה", "לְצוֹרֶךְ", "יָצָאת.", "לְלַמֵּד", "עַל", "בַָּתֵּי", "דִינִין", "שֶׁלֹּא", "יְהוּ", "יוֹשְׁבִין", "בַּשַׁבָּת.", "מַה", "טַעֲמָא.", "נֶאֱמַר", "כָּאן", "בְּכָל", "מוֹשְׁבוֹתֵיכֶם.", "וְנֶאֱמַר", "לְהַלָּן", "וְהָיוּ", "אֵלֶּה", "לְחוּקַּת", "עוֹלָם", "לְדוֹרוֹתֵיכֶם", "בְּכָל", "מוֹשְׁבוֹתֵיכֶם.", "מַה", "מוֹשָׁבוֹת", "שֶׁנֶּאֱמַר", "לְהַלָּן", "בָּתֵּי", "דִּינִין.", "אַף", "מוֹשָׁבוֹת", "שֶׁנֶּאֱמַר", "כָּאן", "בְּבָתֵי", "דִּינִין", "הַכָּתוּב", "מְדַבֵּר.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְדּוּמָא.", "מִכֵּיוָן", "דְּתֵימַר.", "לְצוֹרֶךְ", "יָצָאת.", "כְּמִי", "שֶׁיָּצָאת", "שֶׁלֹּא", "לְצוֹרֶךְ.", "וְדָבָר", "שֶׁיָּצָא", "שֶׁלֹּא", "לְצוֹרֶךְ", "מְלַמֵּד."]

abbrev needed (view labor : Nat) : Bool := if labor = 2 then true else view == 2
abbrev teaches (isAct singledOut : Bool) := isAct && singledOut

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 17).take 2 = ["דְתַנֵּי", "חִזְקִיָּה."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 46).take 1 = ["יִרְמְיָה."]) else
  false


def participant (p : Person) : Bool :=
  if p = «mana-kindling» then decide ((words.drop 1).take 2 = ["רִבִּי", "מָנָא."]) else
  if p = «rebbi-samuel-b-eudaimon» then decide ((words.drop 88).take 4 = ["רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבְדּוּמָא."]) else
  false

theorem textualCase (a : Bool) :
    (participant «mana-kindling» = true ∧
     participant «rebbi-samuel-b-eudaimon» = true) ∧
    ((inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 3).take 7 = ["הַבְעָרָה", "שֶׁלֹּא", "לְצוֹרֶךְ", "יָצָאת.", "הִשְׁתַּחֲוָיָה", "לְצוֹרֶךְ", "יָצָאת."] ∧
     (words.drop 35).take 9 = ["דָּבָר", "שֶׁהוּא", "מַעֲשֶׂה", "מְלַמֵּד.", "דָּבָר", "שֶׁאֵינוֹ", "מַעֲשֶׂה", "אֵינוֹ", "מְלַמֵּד."]) ∧
    (needed 1 1 = false ∧ needed 1 2 = true ∧ (teaches a true = true ↔ a = true))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (participant «mana-kindling» = true ∧
     participant «rebbi-samuel-b-eudaimon» = true) ∧
    ((inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 47).take 11 = ["הַבְעָרָה", "לְצוֹרֶךְ", "יָצָאת.", "לְלַמֵּד", "עַל", "בַָּתֵּי", "דִינִין", "שֶׁלֹּא", "יְהוּ", "יוֹשְׁבִין", "בַּשַׁבָּת."]) ∧
    (needed 2 1 = true ∧ needed 2 2 = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FireAndProstrationSingledOut
