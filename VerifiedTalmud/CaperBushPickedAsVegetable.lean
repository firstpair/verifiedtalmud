import VerifiedTalmud.Catalog
/-! 4:4:2. Category 1 is a vegetable and 2 is seed; the numbers are modii picked or withheld. Withholding two or three modii shows intent for the seed. -/
namespace Talmud.CaperBushPickedAsVegetable
open Catalog

def words : List String := ["הלכה:", "חִזְקִיָּה", "אָמַר", "כֵּיוָן", "שֶׁלָּקַט", "מִמֶּנָּה", "שְׁתַּיִם", "שָׁלֹשׁ", "מוֹדִייוֹת", "בָּאָה", "בְּמַחֲשֶׁבֶת", "יָרָק.", "אַף", "לְעִנְיַין", "הַזֶּרַע", "כֵּן", "כֵּיוָן", "שֶׁמָּנַע", "מִמֶּנָּה", "שְׁתַּיִם", "שָׁלֹשׁ", "מוֹדִייוֹת", "בָּאָה", "לְמַחֲשֶׁבֶת", "הַזֶּרַע.", "זְרָעָהּ", "לִזֶרַע", "מִתְעַשֶּׂרֶת", "לְשֶׁעָבַר.", "זְרָעָהּ", "לְיָרָק", "מִתְעַשֶּׂרֶת", "לָבֹא.", "זְרָעָהּ", "לְזֶרַע", "וּלְיָרָק", "אוֹ", "שֶׁזְּרָעָהּ", "לְזֶרַע", "וְאַחַר", "כָּךְ", "חִישֵּׁב", "עָלֶיהָ", "לְיָרָק", "מְעַשֵּׂר", "מִיזַּרְעָהּ", "עַל", "יַרְקָא", "מִיַּרְקָא", "עַל", "זַרְעָא.", "וְשֶׁלָּקַט", "מִמֶּנָּהּ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה", "אֲבָל", "אִם", "לָקַט", "מִמֶּנָּהּ", "לְאַחַר", "רֹאשׁ", "הַשָּׁנָה", "זַרְעָהּ", "מִתְעַשֵּׂר", "לְשֶׁעָבַר.", "יַרְקָא", "מִתְעַשֵּׂר", "בִּשְׁעַת", "לְקִיטָתוֹ", "עִישּׂוּרוֹ.", "וּכְשֶׁהֵבִיא", "שְׁלִישׁ", "לִפְנֵי", "רֹאשׁ", "הַשָּׁנָה.", "אֲבָל", "אִם", "הֵבִיא", "שְׁלִישׁ", "לְאַחַר", "רֹאשׁ", "הַשָּׁנָה", "בֵּין", "זַרְעָהּ", "בֵּין", "יַרְקָהּ", "מִתְעַשֵּׂר", "לָבֹא."]

abbrev category (pickedModii withheldModii : Nat) : Nat := if 2 ≤ pickedModii then 1 else if 2 ≤ withheldModii then 2 else 0

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 1).take 1 = ["חִזְקִיָּה"]) else
  false

theorem textualCase  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 3).take 6 = ["כֵּיוָן", "שֶׁלָּקַט", "מִמֶּנָּה", "שְׁתַּיִם", "שָׁלֹשׁ", "מוֹדִייוֹת"]) ∧
    (category 2 0 = 1 ∧ category 1 0 = 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     (words.drop 16).take 6 = ["כֵּיוָן", "שֶׁמָּנַע", "מִמֶּנָּה", "שְׁתַּיִם", "שָׁלֹשׁ", "מוֹדִייוֹת"]) ∧
    (category 0 3 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CaperBushPickedAsVegetable
