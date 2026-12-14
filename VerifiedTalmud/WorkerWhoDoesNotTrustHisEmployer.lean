import VerifiedTalmud.Catalog
/-! 7:3:2–4. The flags mark the produce being eaten and the heave having been burned: then the heave is sanctified retroactively. Rebbi Eleazar (רבי לעזר) is linked to rabbi-elazar-b-pedat and Rebbi Hoshaiah to rabbi-oshaya, whose aliases include these spellings. The flags mark being hired by day and working for himself at night; with both he may not, since he reduces his work for the employer. -/
namespace Talmud.WorkerWhoDoesNotTrustHisEmployer
open Catalog

def paragraph2 : List String := ["הלכה:", "רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "הוֹשַׁעְיָה", "עָשׂוּ", "אוֹתוֹ", "שֶׁאֵינוֹ", "מַאֲמִין", "לְבַעַל", "הַבַּיִת.", "פְּשִׁיטָא", "הָדָא", "מִילְתָא", "נִשְׂרְפוּ", "הַפֵּירוֹת", "הַתְּרוּמָה", "בְטִיבּוּלָהּ.", "נִישְׂרְפָה", "הַתְּרוּמָה", "לִכְשֶׁיֵאָכְלוּ", "הַפֵּירוֹת", "קָדְשָׁה", "הַתְּרוּמָה", "לְמַפְרֵעַ."]
def paragraph3 : List String := ["מָהוּ", "חָשַׂ[ךְ]", "מִן", "מֵיכְלֵהּ", "הוּא", "מַפִּיק", "תְּרוּמַת", "מַעֲשֵׂר."]
def paragraph4 : List String := ["תַּנִּי", "לֹא", "יַחֲרוֹשׁ", "אָדָם", "בְּפָרָתוֹ", "בַלַּיְלָה", "וְיַשְׂכִּירֶנָּה", "בַיּוֹם", "לֹא", "יַעֲשֶׂה", "בְתוֹךְ", "שֶׁלּוֹ", "בַלַּיְלָה", "וְיַשְׂכִּיר", "עַצְמוֹ", "בַיּוֹם.", "לֹא", "יַרְעִיב", "עַצְמוֹ", "וְלֹא", "יְסַגֵּף", "עַצְמוֹ", "מִפְּנֵי", "שֶׁהוּא", "מְמַעֵט", "בִּמְלַאכְתּוֹ", "שֶׁל", "בַּעַל", "הַבַּיִת."]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev heaveRetroactive (produceEaten heaveBurned : Bool) : Bool := produceEaten && heaveBurned
abbrev mayWorkAtNight (forEmployerByDay : Bool) (own : Bool) : Bool := !(forEmployerByDay && own)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 3 = ["רִבִּי", "לָעְזָר", "בְּשֵׁם"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 4).take 3 = ["רִבִּי", "הוֹשַׁעְיָה", "עָשׂוּ"]) else
  false

theorem textualCase (e b : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 19).take 7 = ["נִישְׂרְפָה", "הַתְּרוּמָה", "לִכְשֶׁיֵאָכְלוּ", "הַפֵּירוֹת", "קָדְשָׁה", "הַתְּרוּמָה", "לְמַפְרֵעַ."]) ∧
    (heaveRetroactive e b = true ↔ (e = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

theorem consequence (d o : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 42).take 8 = ["לֹא", "יַעֲשֶׂה", "בְתוֹךְ", "שֶׁלּוֹ", "בַלַּיְלָה", "וְיַשְׂכִּיר", "עַצְמוֹ", "בַיּוֹם."]) ∧
    (mayWorkAtNight d o = false ↔ (d = true ∧ o = true)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases o <;> decide

end Talmud.WorkerWhoDoesNotTrustHisEmployer
