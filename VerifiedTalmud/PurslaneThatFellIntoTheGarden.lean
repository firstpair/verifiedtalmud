import VerifiedTalmud.Catalog
/-! 5:3:12. The first flag marks plants grown from heave, the second a seed that disintegrates in the ground. He permitted what grew, since purslane seed disintegrates. The flags are as above. The Mishnah says these may be eaten though their father was heave; growth from a seed that does not disintegrate is heave, an assumption from the wider law. -/
namespace Talmud.PurslaneThatFellIntoTheGarden
open Catalog

def words : List String := ["כֵּינִי", "מַתְנִיתָא", "זֶרַע", "הַסִּילִיּוֹן", "שֶׁל", "לוּף.", "חָדָא", "אִיתָא", "הֲוָה", "לָהּ", "יַרְבּוּזִין", "דִּתְרוּמָה", "גַּו", "כִּפְתָּהּ", "נָפְלוּ", "לְגִינְתָא", "וְצָמְחוּן.", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן", "וְשָׁרָא.", "אָמַר", "לֵיהּ", "רִבִּי", "חִיָיה", "בַּר", "וָוא", "וְלֹא", "מַתְנִיתָא", "הִיא", "שֶׁאַף", "עַל", "פִּי", "שֶׁאֲבִיהֶן", "תְּרוּמָה", "הֲרֵי", "אֵילּוּ", "יֵאָכֵלוּ.", "אָמַר", "לֵיהּ", "בַּבְלַיָיא", "מִן", "דְגָלִיָית", "לָךְ", "חַסְפָּא", "אַשְׁכָּחַת", "מַרְגָּנִיתָא", "אַתְּ", "אָמַר", "וְלָאו", "מַתְנִיתָא", "הִיא."]

abbrev mayEatGrowth (fromHeave seedDisintegrates : Bool) := !fromHeave || seedDisintegrates

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 4 = ["קוֹמֵי", "רִבִּי", "יוֹחָנָן", "וְשָׁרָא."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 25).take 5 = ["רִבִּי", "חִיָיה", "בַּר", "וָוא", "וְלֹא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 17).take 6 = ["אָתָא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "יוֹחָנָן", "וְשָׁרָא."]) ∧
    (mayEatGrowth true true = true ∧ mayEatGrowth false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 32).take 8 = ["שֶׁאַף", "עַל", "פִּי", "שֶׁאֲבִיהֶן", "תְּרוּמָה", "הֲרֵי", "אֵילּוּ", "יֵאָכֵלוּ."]) ∧
    (mayEatGrowth true true = true ∧ mayEatGrowth true false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.PurslaneThatFellIntoTheGarden
