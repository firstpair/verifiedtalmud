import VerifiedTalmud.Catalog
/-! 2:1:9. The ten days in the interpretation reported by Ḥilfai. Compare a seven-day interval and the remaining days without drawing a medical inference. -/
namespace Talmud.HilfaiTenDays
open Catalog

def words : List String := ["מַה", "חֲמִית", "מֵימַר", "מֵת", "לִֹשְלֹשָׁה", "יָמִים", "מֵת", "בְּמַגֵּפָה.", "חִילְפַיי", "בַּר", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ", "אָמַר", "שָׁמְעִית", "קָלֵיהּ", "דְּרבי", "דְרָשׁ", "וַיְהִי", "כַּעֲשֶׂרֶת", "הַיָּמִים", "וַיִּגֹּף", "יי", "אֶת", "נָבָל", "וַיָּמֹת.", "תָּ‎‎לָה", "לוֹ", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "שִׁבְעַת", "יְמֵי", "אֶבְלוֹ", "שֶׁלִּשְׁמוּאֵל", "שֶׁלֹּא", "יִתְעָרֵב", "אֶבְלוּ", "עִם", "הַצַּדִּיק", "וְעָשָׂה", "עוֹד", "שְׁלֹשָׁה", "יָמִים", "וּמֵת", "בַּמַּגֵּפָה.", "רִבִי", "חַגַּיי", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "נַחְמָן", "לַעֲשֶׂרֶת", "יָמִים", "אֵין", "כְּתִיב", "כָּאן", "אֶלָּא", "כַּעֲשֶׂרֶת", "הַיָּמִים.", "תָּלָה", "לוֹ", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "עֲשָׂרָה", "יָמִים", "כַּעֲשֶׂרֶת", "יָמִים", "שֶׁבֵּין", "רֹאשׁ", "הַשָּׁנָה", "לְיוֹם", "הַכִּיפּוּרִים", "שֶׁמָּא", "יַעֲשֶׂה", "תְשׁוּבָה", "וְלֹא", "עָשָׂה."]

def total (mourning additional : Nat) := mourning + additional

def inPassage (p : Person) : Bool :=
  if p = «hilfai-the-grandson-of-rebbi-abbahu» then decide ((words.drop 8).take 5 = ["חִילְפַיי", "בַּר", "בְּרֵיהּ", "דְּרִבִּי", "אַבָּהוּ"]) else
  if p = «naval» then decide ((words.drop 24).take 1 = ["נָבָל"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 34).take 1 = ["שֶׁלִּשְׁמוּאֵל"]) else
  false

theorem three (n : Nat) :
    (inPassage «hilfai-the-grandson-of-rebbi-abbahu» = true ∧
     inPassage «naval» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 31).take 4 = ["שִׁבְעַת", "יְמֵי", "אֶבְלוֹ", "שֶׁלִּשְׁמוּאֵל"] ∧
     (words.drop 40).take 4 = ["וְעָשָׂה", "עוֹד", "שְׁלֹשָׁה", "יָמִים"]) ∧
    (total 7 n = 10 ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  unfold total
  omega

theorem nonunique  :
    (inPassage «hilfai-the-grandson-of-rebbi-abbahu» = true ∧
     inPassage «naval» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 19).take 2 = ["כַּעֲשֶׂרֶת", "הַיָּמִים"] ∧
     (words.drop 68).take 7 = ["כַּעֲשֶׂרֶת", "יָמִים", "שֶׁבֵּין", "רֹאשׁ", "הַשָּׁנָה", "לְיוֹם", "הַכִּיפּוּרִים"]) ∧
    (total 7 3 = total 0 10 ∧ (7 : Nat) ≠ 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HilfaiTenDays
