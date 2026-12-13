import VerifiedTalmud.Catalog
/-! 6:1:11. Elapsed time begins at zero. Rabbi Yirmeya applies the status immediately. Rabbi Simon’s forty-day wait produces a different answer precisely for the first forty integral elapsed times. On Rabbi Simon’s reckoning, a fresh inspection can reverse an earlier negative finding exactly when the intervening time makes up at least the days that were still missing. -/
namespace Talmud.SimonAndYirmeyaOnTheFortyDayDecree
open Catalog

def words : List String := ["אֵימָתַי", "הִיא", "טְמֵיאָה", "מִשּׁוּם", "אֶרֶץ", "הָעַמִּים.", "אָמַר", "רִבִּי", "סִימוֹן", "מִשֶּׁתִּשְׁהֵא", "הַגְּזֵירָה", "אַרְבָּעִים", "יוֹם.", "אָמַר", "רִבִּי", "יִרְמְיָה", "וְלֹא", "בְטָעוּת", "אָנוּ", "מַחֲזִיקִים", "אֶלָּא", "מִיַּד", "הִיא", "טְמֵיאָה", "מִשּׁוּם", "אֶרֶץ", "הָעַמִּים.", "אָמַר", "רִבִּי", "מָנָא", "לֹא", "כֵן", "אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "זְעִירָא", "מִן", "מַה", "דְתַנֵּי", "גִּנַּיָיה", "דְאַשְׁקְלוֹן", "הָדָא", "אָמְרָה", "אַשְׁקְלוֹן", "כִּלְחוּץ.", "וְכִי", "צוֹר", "אֵינוֹ", "אָסוּר", "לֵילֵךְ", "לְשָׁם", "וְהַקּוֹנֶה", "שָׁם", "אֵינוֹ", "מִתְחַיֵיב", "דְּלָא", "תִיסְבּוֹר", "מֵימַר", "אוֹף", "הָכָא", "כֵן", "לְפִיכָךְ", "נִמְנוּ", "עָלֶיהָ", "לְפוֹטְרָהּ", "מִן", "הַמַּעְשְׂרוֹת."]

def afterDelay (elapsed : Nat) := 40 ≤ elapsed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simon» then decide ((words.drop 7).take 2 = ["רִבִּי", "סִימוֹן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 14).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 38).take 2 = ["רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 9).take 4 = ["מִשֶּׁתִּשְׁהֵא", "הַגְּזֵירָה", "אַרְבָּעִים", "יוֹם."] ∧
     (words.drop 21).take 6 = ["מִיַּד", "הִיא", "טְמֵיאָה", "מִשּׁוּם", "אֶרֶץ", "הָעַמִּים."]) ∧
    (¬ afterDelay d ↔ d ≤ 39) := by
  refine ⟨by decide, ?_⟩
  unfold afterDelay
  omega

theorem consequence (d t : Nat) :
    (inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 6).take 7 = ["אָמַר", "רִבִּי", "סִימוֹן", "מִשֶּׁתִּשְׁהֵא", "הַגְּזֵירָה", "אַרְבָּעִים", "יוֹם."]) ∧
    (¬ afterDelay d → (afterDelay (d+t) ↔ 40-d ≤ t)) := by
  refine ⟨by decide, ?_⟩
  unfold afterDelay
  omega

end Talmud.SimonAndYirmeyaOnTheFortyDayDecree
