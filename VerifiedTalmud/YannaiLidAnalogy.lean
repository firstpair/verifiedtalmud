import VerifiedTalmud.Catalog
/-! 10:2:2. The formula occurs twice. Only the interrogative intervenes between the two instances. After the repeated formula, contact of liquid with the vessel precedes contact of the loaf with the lid. -/
namespace Talmud.YannaiLidAnalogy
open Catalog

def words : List String := ["הלכה:", "אָמַר", "רִבִּי", "זְעִירָא", "בְּעוֹן", "קוֹמֵי", "רִבִּי", "יַנַּאי", "נְתָנוֹ", "עַל", "פִּי", "מְגוּפַת", "חָבִית", "מַהוּ.", "אָמַר", "לוֹן", "יַגִּיד", "עָלָיו", "רֵיעוֹ.", "מַהוּ", "יַגִּיד", "עָלָיו", "רֵיעוֹ.", "אָמַר", "רִבִּי", "יוֹסֵי", "כְּהָדָא", "דְתַנִּינָן", "תַּמָּן", "חָבִית", "מְלֵיאָה", "פֵירוֹת", "וּנְתוּנָה", "לְתוֹךְ", "הַמַּשְּׁקִין", "אוֹ", "שֶׁמְּלֵיאָה", "מַשְׁקִין", "וּנְתוּנָה", "לְתוֹךְ", "הַפֵּירוֹת.", "כְּמַה", "דְאַתְּ", "אָמַר", "תַּמָּן", "וְהוּא", "שֶׁיְּהֵא", "הַמַּשְׁקִין", "נוֹגְעִין", "בְּחָבִיּוֹת.", "וְהָכָא", "וְהוּא", "שֶׁתְּהֵא", "כִכָּר", "נוֹגַעַת", "בִּמְגוּפָה.", "אָמַר", "רִבִּי", "מָנָא", "וּמִינָהּ", "כְּמַה", "דְתֵימָא", "וְהוּא", "שֶׁיְּהוּ", "מַשְׁקִין", "נוֹגְעִין", "בְּחָבִיּוֹת", "עַצְמָהּ.", "וְאַף", "הָכָא", "וְהוּא", "שֶׁתְּהֵא", "כִכָּר", "נוֹגַעַת", "בִּמְגוּפָה", "עַצְמָהּ.", "מִילְתֵיהּ", "אָמַר", "אֲפִילוּ", "בְצוֹנֶנֶת.", "אָמַר", "רִבִּי", "בָא", "בְּצוֹנֶנֶת", "הֲוָה", "עוּבְדָא.", "וְהָא", "תַנִּינָן", "חַמָּה.", "אָמַר", "רַב", "חִסְדָּא", "שֶׁלֹֹּא", "תֹאמַר", "הוֹאִיל", "וְהַהֶבֶל", "כּוֹבֵשׁ", "יְהֵא", "מוּתָּר."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 16).take 3).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 7).take 1 = ["יַנַּאי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 5).take 3 = ["קוֹמֵי", "רִבִּי", "יַנַּאי"] ∧
     (words.drop 14).take 5 = ["אָמַר", "לוֹן", "יַגִּיד", "עָלָיו", "רֵיעוֹ."] ∧
     (words.drop 19).take 4 = ["מַהוּ", "יַגִּיד", "עָלָיו", "רֵיעוֹ."]) ∧
    (hits.length = 2 ∧ hits.headD 0 + 4 = hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     (words.drop 47).take 3 = ["הַמַּשְׁקִין", "נוֹגְעִין", "בְּחָבִיּוֹת."] ∧
     (words.drop 53).take 3 = ["כִכָּר", "נוֹגַעַת", "בִּמְגוּפָה."]) ∧
    (hits.getLast?.getD 0 < 47 ∧ 47 < 53) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YannaiLidAnalogy
