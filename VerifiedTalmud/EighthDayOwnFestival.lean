import VerifiedTalmud.Catalog
/-! 1:6:3. Count the four items of the list one at a time. Add the two offerings named at the end of the paragraph. -/
namespace Talmud.EighthDayOwnFestival
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "וְתַנֵּי", "כֵן.", "שְׁמִינִי", "רֶגֶל", "בִּפְנֵי", "עַצְמוֹ.", "פַּיִיס", "בִּפְנֵי", "עַצְמוֹ.", "בְּרָכָה", "בִּפְנֵי", "עַצְמָהּ.", "קָרְבָּן", "בִּפְנֵי", "עַצְמוֹ.", "רֶגֶל.", "דְּאָמַר", "רִבִּי", "אַבּוּן", "בְּשֵׁם", "רִבִּי", "אָחָא.", "בְּכוּלְּהֹם", "כְּתִיב", "וּבַיּוֹם", "וְכָאן", "כְּתִיב", "בַּיּוֹם.", "לְלַמְּדָךְ", "שֶׁהוּא", "רֶגֶל", "בִּפְנֵי", "עַצְמוֹ.", "פַּיִיס.", "אָמַר", "רִבִּי", "יוֹסֵי.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "בַּשְּׁמִינִי", "חָזְרוּ", "לַפַּיֵיס", "כִּרְגָלִים.", "בְּרָכָה.", "אָמַר", "רִבִּי", "לָא.", "זְמָן.", "קָרְבָּן.", "פַּר", "אֶחָד", "אַיִל", "אֶחָד."]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-abun-jerusalem» then decide ((words.drop 21).take 1 = ["אַבּוּן"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 49).take 2 = ["רִבִּי", "לָא."]) else
  false

theorem textualCase (a b c d : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 6).take 12 = ["רֶגֶל", "בִּפְנֵי", "עַצְמוֹ.", "פַּיִיס", "בִּפְנֵי", "עַצְמוֹ.", "בְּרָכָה", "בִּפְנֵי", "עַצְמָהּ.", "קָרְבָּן", "בִּפְנֵי", "עַצְמוֹ."]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → a + b + c + d = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (bull ram : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-abun-jerusalem» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 53).take 4 = ["פַּר", "אֶחָד", "אַיִל", "אֶחָד."]) ∧
    (bull = 1 → ram = 1 → bull + ram = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EighthDayOwnFestival
