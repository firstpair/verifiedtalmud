import VerifiedTalmud.Catalog
/-! 7:7:4–5. The flag records that there was an actual case. The second flag marks a trellised vine, which is examined as a matter of course. -/
namespace Talmud.TrellisVineAndForgetting
open Catalog

def paragraph4 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "מַעֲשֶׂה", "הָיָה", "וְהוֹרוּ", "כְּרִבִי", "יוֹסֵי."]
def paragraph5 : List String := ["לֵית", "הָדָא", "פְלִיגָא", "עַל", "רִבִּי", "יוֹחָנָן", "דְּרִבִּי", "יוֹחָנָן", "אָמַר", "מִכֵּיוָן", "שֶׁעָבַר", "עָלָיו", "וּשְׁכָחוֹ", "הֲרֵי", "הוּא", "שִׁכְחָה.", "שַׁנְיָיא", "הִיא", "בְּעָרִיס", "שֶׁדַּרְכּוֹ", "לִבָּחֵן.", "וַאֲפִילוּ", "עַל", "רִבִּי", "הוֹשַׁעְיָא", "לֵית", "הִיא", "פְלִיגָא", "דְּרִבִּי", "הוֹשַׁעְיָא", "אָמַר", "רוֹמֵס", "הָיִיתִי", "זֵתִים", "עִם", "רִבִּי", "חִיָיא", "הַגָּדוֹל", "אָמַר", "לִי", "כָּל", "זַיִת", "שֶׁאַתְּ", "יָכוֹל", "לִפְשׁוֹט", "יָדָךְ", "לִיטְּלוֹ", "אֵינוֹ", "שִׁכְחָה.", "שַׁנְיָיא", "הִיא", "שֶׁכָּל", "רוֹגָלִיּוּת", "וְרוֹגָלִיּוּת", "אוּמָן", "בִּפְנֵי", "עַצְמוֹ."]

def words : List String := paragraph4 ++ paragraph5
def rulingFollows (precedent : Bool) : Option Person := if precedent then some «rabbi-yose-b-chalafta» else none
abbrev forgotten (passedAndForgot inspectedByHabit : Bool) := passedAndForgot && !inspectedByHabit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 6).take 2 = ["כְּרִבִי", "יוֹסֵי."]) else
  if p = «rabbi-oshaya» then decide ((words.drop 31).take 2 = ["רִבִּי", "הוֹשַׁעְיָא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 43).take 3 = ["רִבִּי", "חִיָיא", "הַגָּדוֹל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 3).take 3 = ["מַעֲשֶׂה", "הָיָה", "וְהוֹרוּ"]) ∧
    (rulingFollows true = some «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 17).take 6 = ["מִכֵּיוָן", "שֶׁעָבַר", "עָלָיו", "וּשְׁכָחוֹ", "הֲרֵי", "הוּא"]) ∧
    (forgotten true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TrellisVineAndForgetting
