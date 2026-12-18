import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RhodesInquiry
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 8:2:12.
MODELING: Romanus reports a favorable ruling on the investigated family. Test whether observing the result decides between the exclusive and common-ground explanations proposed. Flags stand for available explanations. -/

def account (p : Person) (observed : Prop) (exclusive : Prop) (shared : Prop) := p=«rabbi-romanus» ∧ observed ∧ (exclusive ∨ shared)

def attribution12 : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "מַעֲשֶׂה", "בְּמִשְׁפָּחָה", "אַחַת", "בְרוֹדוֹס", "שֶׁהָיוּ", "קוֹרִין", "עָלֶיהָ", "עִרְעֵר", "וְשָּׁלַח", "רִבִּי", "אֶת", "רִבִּי", "רוֹמָנוּס", "לְבוֹדְקָהּ.", "וּבָדַק", "וּמָצָא", "שֶׁנִּתְגַּיְירָה", "זְקֵינָתָהּ", "פָּחוֹת", "מִבַּת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד.", "וְהִכְשִׁירָהּ", "לִכְהוּנָּה.", "רַב", "הוֹשַׁעְיָה", "אָמַר", "כְּרִבִּי", "שִׁמְעוֹן", "הִכְשִׁירָהּ.", "אָמַר", "רִבִּי", "זְעִירָה.", "דִּבְרֵי", "הַכֹּל", "הִיא", "הָכָא.", "דְּאָמַר", "רִבִּי", "זְעִירָה", "בְשֵׁם", "רַב", "אָדָא", "בַּר", "אַחֲוָוא", "רִבִּי", "יוּדָן", "מַטֵּי", "בָהּ", "בְּשֵׁם", "רַב.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "וְולַד", "בּוֹגֶרֶת", "כָּשֵׁר.", "שֶׁהִיא", "בְלֹא", "תַעֲשֶׂה", "שֶׁהוּא", "בָא", "מִכֹּחַ", "עֲשֵׂה.", "וְהוּא", "אִשָּׁה", "בִבְתוּלֶיהָ", "יִקָּח", "וְלֹא", "בוֹגֶרֶת.", "כָּל", "לֹא", "תַעֲשֶׂה", "שֶׁהוּא", "בָא", "מִכֹּחַ", "עֲשֵׂה", "עֲשֵׂה", "הוּא.", "וְדִכְוָותָהּ", "כִּי", "אִם", "בְּתוּלָה", "מֵעַמָּיו", "יִקַּח", "אִשָּׁה", "וְלֹא", "גִיּוֹרֶת.", "כָּל", "לֹא", "תַעֲשֶׂה", "שֶׁהוּא", "בָּא", "מִכֹּחַ", "עֲשֵׂה", "עֲשֵׂה", "הוּא.", "הָתִיב", "רִבִּי", "הוֹשַׁעְיָה.", "הֲרֵי", "שֵׁינִי", "לְמִצְרִי", "שֶׁהוּא", "בְּלֹא", "תַעֲשֶׂה", "שֶׁהוּא", "בָּא", "מִכֹּחַ", "עֲשֵׂה", "עֲשֵׂה", "הוּא.", "חָזַר", "רִבִּי", "הוֹשַׁעְיָה", "וְאָמַר.", "לֹא", "דוֹמֶה", "עֲשֵׂה", "שֶׁבְּיִשְׂרָאֵל", "לַעֲשֵׂה", "שֶׁבַּכֹּהֲנִים.", "עֲשֵׂה", "שֶׁבְּיִשְׂרָאֵל", "אָסוּר", "בַּכֹּל.", "עֲשֵׂה", "שֶׁבַּכֹּהֲנִים", "אָסוּר", "בַּכֹּהֲנִים", "וּמוּתָּר", "בִּלְוִיִם", "וּבְיִשְׂרָאֵל."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-idi» then decide ((attribution12.drop 0).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אִידִי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution12.drop 5).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabi» then decide ((attribution12.drop 17).take 2 = ["וְשָּׁלַח", "רִבִּי"]) else
  if p = «rav-hoshaya» then decide ((attribution12.drop 35).take 2 = ["רַב", "הוֹשַׁעְיָה"]) else
  if p = «shimon-bar-yochai» then decide ((attribution12.drop 38).take 2 = ["כְּרִבִּי", "שִׁמְעוֹן"]) else
  if p = «rav-zera» then decide ((attribution12.drop 41).take 3 = ["אָמַר", "רִבִּי", "זְעִירָה."]) else
  if p = «rav-adda-b-achvah» then decide ((attribution12.drop 52).take 4 = ["רַב", "אָדָא", "בַּר", "אַחֲוָוא"]) else
  if p = «rabbi-yudan» then decide ((attribution12.drop 56).take 2 = ["רִבִּי", "יוּדָן"]) else
  if p = «rav» then decide ((attribution12.drop 60).take 2 = ["בְּשֵׁם", "רַב."]) else
  if p = «rabbi-abahu» then decide ((attribution12.drop 62).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution12.drop 65).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-oshaya» then decide ((attribution12.drop 110).take 3 = ["הָתִיב", "רִבִּי", "הוֹשַׁעְיָה."]) else
  false

theorem nonidentification  : (participant «rabbi-yaakov-b-idi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabi» = true ∧
     participant «rav-hoshaya» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-adda-b-achvah» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rav» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (account «rabbi-romanus» True False True ∧ account «rabbi-romanus» True True False) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

theorem discriminatingPremise (observed : Prop) (exclusive : Prop) (shared : Prop) : (participant «rabbi-yaakov-b-idi» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «rabi» = true ∧
     participant «rav-hoshaya» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rav-zera» = true ∧
     participant «rav-adda-b-achvah» = true ∧
     participant «rabbi-yudan» = true ∧
     participant «rav» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-oshaya» = true) ∧
    (account «rabbi-romanus» observed exclusive shared → ¬shared → exclusive) := by
  refine ⟨by decide, ?_⟩
  unfold account at *
  grind

end Talmud.RhodesInquiry
