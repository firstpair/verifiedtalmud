import VerifiedTalmud.Catalog
/-! 3:1:7. With ordinary usage already prohibiting wine on that day, Rabbi Yoshiya’s stricter-only use of biblical language cannot overturn the restriction under either reading of the biblical term. Against Rabbi Yoḥanan’s ordinary usage, the additional biblical reading can change the result only in the opposite direction to the initially proposed example. -/
namespace Talmud.YoshiahAndTheFestivalVow
open Catalog

def words : List String := ["פיס׳.", "הַנּוֹדֵר", "מִן", "הַמָּזוֹן", "מוּתָּר", "בַּמַּיִם", "וּמֶלַח.", "תַּמָּן", "תַנִּינָן.", "הַנּוֹדֵר", "מִן", "הַמְבוּשָּׁל", "מוּתָּר", "בַּצָּלִי", "וּבַשָּׁלוּק.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "שֶׁהַשָׁלוּק", "קָרוּי", "מְבוּשָּׁל.", "דְּתַנִּינָן.", "הָיָה", "מְבַשֵּׁל", "אֶת", "הַשְּׁלָמִים", "אוֹ", "שׁוֹלְקָן.", "וְקַרְיָיא", "אָמַר", "שֶׁהַצָּלוּי", "קָרוּי", "מְבוּשָּׁל.", "שֶׁנֶּאֱמַר", "וַיְבַשְּׁלוּ", "אֶת", "הַפֶּסַח", "בָּאֵשׁ.", "אִין", "תֵּימַר.", "שֶׁלֹּא", "כַהֲלָכָה.", "רִבִּי", "יוֹנָה", "בּוֹצְרַיָיה", "אָמַר", "כַּמִּשְׁפָּט.", "מַתְנִיתָא", "שֶׁהַשָׁלוּק", "קָרוּי", "מְבוּשָּׁל.", "וְקַרְיָיא", "אָמַר", "שֶׁהַצָּלוּי", "קָרוּי", "מְבוּשָּׁל.", "וְתַנִּינָן.", "הַנּוֹדֵר", "מִן", "הַמְבוּשָּׁל", "מוּתָּר", "בַָּצָּלִי", "וּבַשָּׁלוּק.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הִילְּכוּ", "בִנְדָרִים", "אַחַר", "לְשׁוֹן", "בְּנֵי", "אָדָם.", "אָמַר", "רִבִּי", "יֹאשַׁיָּה.", "הִילְּכוּ", "בִנְדָרִים", "אַחַר", "לְשׁוֹן", "תּוֹרָה.", "מַה", "נְפַק", "בֵּינֵיהוֹן.", "אָמַר.", "קוֹנָם", "יַיִן", "שֶׁאֲנִי", "טוֹעֵם", "בַּחַג.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "אָסוּר", "בְּיוֹם", "טוֹב", "הָאַחֲרוֹן.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יֹאשַׁיָּה", "מוּתָּר.", "אוֹף", "רִבִּי", "יֹאשַׁיָּה", "מוֹדֶה", "שֶׁהוּא", "אָסוּר.", "לֹא", "אָמַר", "רִבִּי", "יֹאשַׁיָּה", "אֶלָּא", "לְחוֹמָרִן."]

def stricter (ordinary biblical : Bool) := ordinary || biblical

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 64).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 73).take 2 = ["רִבִּי", "יֹאשַׁיָּה."]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 89).take 8 = ["עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן", "אָסוּר", "בְּיוֹם", "טוֹב", "הָאַחֲרוֹן."] ∧
     (words.drop 102).take 6 = ["אוֹף", "רִבִּי", "יֹאשַׁיָּה", "מוֹדֶה", "שֶׁהוּא", "אָסוּר."]) ∧
    (stricter true b = true ∧ stricter true b = stricter true (!b)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (o b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 66).take 6 = ["הִילְּכוּ", "בִנְדָרִים", "אַחַר", "לְשׁוֹן", "בְּנֵי", "אָדָם."] ∧
     (words.drop 108).take 6 = ["לֹא", "אָמַר", "רִבִּי", "יֹאשַׁיָּה", "אֶלָּא", "לְחוֹמָרִן."]) ∧
    (stricter o b ≠ o ↔ o = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

end Talmud.YoshiahAndTheFestivalVow
