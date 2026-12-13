import VerifiedTalmud.Catalog
/-! 9:1:2. Restrict the comparison to added categories beyond impurity and distance. Rabbi Zeira’s extension changes the answer exactly for a deliberate omission of the first offering outside Rabbi Yishmael’s two added cases. Once mistake, compulsion and deliberate omission exhaust the possibilities, Rabbi Ḥiyya’s expanded list makes missing the first offering the common condition. This does not equate the penalties. -/
namespace Talmud.YishmaelAndTheSecondPassover
open Catalog

def words : List String := ["הלכה:", "מִי", "שֶׁהָיָה", "טָמֵא", "כול׳.", "טָמֵא", "לָנֶפֶשׁ.", "אֵין", "לִי", "אֶלָּא", "טָמֵא", "לַנֶּפֶשׁ.", "אֲנוּסִּים", "אוֹ", "שׁוֹגְגִין", "מְנַיִין.", "תַּלְמוּד", "לוֹמַר", "אִישׁ", "אִישׁ.", "[רִיבָה]", "עַד", "כְּדוֹן", "כְּרִבִּי", "עֲקִיבָה.", "כְּרִבִּי", "יִשְׁמָעֵאל.", "תַּנֵּי", "רִבִּי", "יִשְׁמָעֵאל.", "לֹא", "טָמֵא", "נֶפֶשׁ", "כַּהֲרֵי", "דֶרֶךְ", "רְחוֹקָה", "וְלֹא", "דֶרֶךְ", "רְחוֹקָה", "כַּהֲרֵי", "טָמֵא", "נֶפֶשׁ.", "הַצַּד", "הַשָּׁוֶה", "שֶׁבָּהֶן", "שֶׁלֹּא", "עָשָׂה", "אֶת", "הָרִאשׁוֹן", "יַעֲשֶׂה", "אֶת", "הַשֵּׂינִי.", "אַף", "אֲנִי", "אַרְבֶּה", "אֲנוּסִּין", "אוֹ", "שׁוֹגְגִין", "שֶׁלֹּא", "עָשׂוּ", "אֶת", "הָרִאשׁוֹן", "יַעֲשׂוּ", "אֶת", "הַשֵּׂינִי.", "מֵזִיד", "מְנַיִין.", "אָמַר", "רִבִּי", "זְעוּרָה.", "וְהָאִישׁ", "לְרַבּוֹת", "אֶת", "הַמֵּזִיד.", "אֲנָן", "תַּנִּינָן.", "שָׁגַג", "אוֹ", "נֶאֱנַס.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "שָׁגַג", "אוֹ", "נֶאֱנַס", "אוֹ", "הֵזֵיד.", "אָמַר", "רִבִּי", "יוֹסֵה.", "מַתְנִיתָא", "אְמְרָה", "כֵן.", "שֶׁאֵילּוּ", "פְּטוּרִין", "מִן", "הַהִכָּרֵת", "וְאֵילּוּ", "חַיָיבִין", "בַּהִכָּרֵת.", "מַה", "אִית", "לָךְ", "חַיָיב", "בְּהִכָּרֵת.", "לֹא", "מֵזִיד."]

def earlier (missed involuntary mistaken : Bool) := missed && (involuntary || mistaken)
def expanded (m i e deliberate : Bool) := earlier m i e || (m && deliberate)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 28).take 2 = ["רִבִּי", "יִשְׁמָעֵאל."]) else
  if p = «rav-zera» then decide ((words.drop 68).take 2 = ["רִבִּי", "זְעוּרָה."]) else
  if p = «rabbi-chiyya» then decide ((words.drop 80).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase (m i e d : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 54).take 11 = ["אַרְבֶּה", "אֲנוּסִּין", "אוֹ", "שׁוֹגְגִין", "שֶׁלֹּא", "עָשׂוּ", "אֶת", "הָרִאשׁוֹן", "יַעֲשׂוּ", "אֶת", "הַשֵּׂינִי."] ∧
     (words.drop 70).take 4 = ["וְהָאִישׁ", "לְרַבּוֹת", "אֶת", "הַמֵּזִיד."]) ∧
    (expanded m i e d ≠ earlier m i e ↔ m = true ∧ d = true ∧ i = false ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases i <;> cases e <;> cases d <;> decide

theorem consequence (i e d m : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 82).take 5 = ["שָׁגַג", "אוֹ", "נֶאֱנַס", "אוֹ", "הֵזֵיד."]) ∧
    ((i || e || d) = true → expanded m i e d = m) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases e <;> cases d <;> cases m <;> decide

end Talmud.YishmaelAndTheSecondPassover
