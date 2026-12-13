import VerifiedTalmud.Catalog
/-! 4:8:3. The bed and the stump present separate questions in a field sale. -/
namespace Talmud.NamedBedAndSycamoreStump
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "יֵשׁ", "שָׁם", "עֲרוּגָה", "שֶׁהִיא", "שִׁשָׁה", "עַל", "שִׁישָׁה", "וְיֵשׁ", "לָהּ", "שֵׁם", "בִּפְנֵי", "עַצְמָהּ", "אֵינָהּ", "מְכוּרָה.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "הַקּוֹנֶה", "סַדַּן", "שִׁקְמָה", "בְּתוֹךְ", "שֶׁלַּחֲבֵירוֹ", "מַחֲולֹקֶת", "רִבִּי", "יִשְׁמָעֵאל", "בֵּרִבִּי", "יוֹסֵי", "וְרַבָּנִין.", "רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "אוֹמֵר.", "קָנָה", "קַרְקַע.", "וְרַבָּנִין", "אָמְרִין.", "לֹא", "קָנָה.", "רִבִּי", "חִיָיה", "בַּר", "וָוא", "שָׁאַל.", "מָכַר", "לוֹ", "כָּל", "הָאִילָן", "וְשִׁיֵיר", "לוֹ", "סַדַּן", "שִׁקְמָה.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי.", "קָנָה", "קַרְקַע.", "עַל", "דַּעְתִּין", "דְּרַבָּנִין.", "לֹא", "קָנָה", "קַרְקַע.", "רִבִּי", "יִצְחָק", "בַּר", "טֶבְלַיי", "שָׁאַל.", "מָכַר", "לוֹ", "כָּל", "הָאִילָן", "וְזַיִת", "שֶׁבְּמָקוֹם", "פְּלוֹנִי", "כָּל", "זֵיתִים", "שֶׁיֵּשׁ", "שָׁם", "מְכוּרִין.", "רִבִּי", "יוּדָן", "בֵּירִבִּי", "יִשְׁמָעֵאל", "שָׁאַל.", "הַקּוֹנֶה", "ג̇", "כִיתֵּי", "קָנִים", "קָנָה", "אֶרֶז", "גָּדוֹל", "שֶׁבְּאֶרֶץ", "יִשְׂרָאֵל."]

def specialBed (l w : Nat) (named : Bool) := l = 6 ∧ w = 6 ∧ named = true
def ground (yishmael reserved : Bool) := (yishmael && !reserved, yishmael && reserved)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 28).take 4 = ["רִבִּי", "יִשְׁמָעֵאל", "בֵּרִבִּי", "יוֹסֵי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 44).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "וָוא"]) else
  false

theorem bed (l w : Nat) (n : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 14 = ["יֵשׁ", "שָׁם", "עֲרוּגָה", "שֶׁהִיא", "שִׁשָׁה", "עַל", "שִׁישָׁה", "וְיֵשׁ", "לָהּ", "שֵׁם", "בִּפְנֵי", "עַצְמָהּ", "אֵינָהּ", "מְכוּרָה."]) ∧
    (specialBed l w n → l*w = 36 ∧ n = true) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  decide

theorem ownership (y r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 33).take 7 = ["רִבִּי", "יִשְׁמָעֵאל", "בֵּירִבִּי", "יוֹסֵי", "אוֹמֵר.", "קָנָה", "קַרְקַע."] ∧
     (words.drop 49).take 8 = ["מָכַר", "לוֹ", "כָּל", "הָאִילָן", "וְשִׁיֵיר", "לוֹ", "סַדַּן", "שִׁקְמָה."]) ∧
    ((ground y r).1 ≠ (ground y r).2 ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases r <;> decide

end Talmud.NamedBedAndSycamoreStump
