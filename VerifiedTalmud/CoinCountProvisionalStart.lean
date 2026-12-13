import VerifiedTalmud.Catalog
/-! 2:1:18. Compare provisional effect from the first coin with effect at completion, for positive prices. The closing line reports a retraction by Rabbi Yoḥanan. The first coin and completion coincide for a one-coin price, even on the two readings before the retraction. -/
namespace Talmud.CoinCountProvisionalStart
open Catalog

def words : List String := ["כִּינְסִי", "לִי", "סֶלַע", "זוֹ.", "וּבִשְׁעַת", "מַתָּנָה", "אָמַר", "לָהּ.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי.", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת.", "אִם", "מִשֶׁנְּתָנָהּ", "לָהּ.", "רָצָת", "מְקוּדֶּשֶׁת", "לֹא", "רָצָת", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "הֵילָךְ", "סֶלַע", "זוֹ", "שֶׁאֲנִי", "חַיָיב", "לָךְ.", "וּבִשְׁעַת", "מַתָּנָה", "אָמַר", "לָהּ.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי.", "רָצָת", "מְקוּדֶּשֶׁת.", "וְאִם", "לָאו", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "אִם", "מִשֶׁבָּאָת", "לְתוֹךְ", "יָדָהּ", "אָמַרה", "לָהּ.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי.", "אַף", "עַל", "פִּי", "שֶׁשְּׁנֵיהֶן", "רוֹצִין", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "כֵּיצַד", "יַעֲשֶׂה.", "יִטְּלֵינוּ", "מִמֶּנָּה", "וְיַחֲזוֹר", "וְיִתְּנֶינּוּ", "לָהּ", "וְיֹאמַר", "לָהּ.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי.", "הִתְקַדְּשִׁי", "לִי", "בִּמְנָא", "זוֹ.", "וְנִמְצָא", "חָסֵר", "דֵּינָר.", "אֵינָהּ", "מְקוּדֶּשֶׁת.", "הָיָה", "בָוֹ", "דֵּינָר", "רַע", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת.", "וְהוּא", "שֶׁיַּחֲלִיף.", "הָיָה", "מוֹנֶה", "רִאשׁוֹן", "רִאשׁוֹן", "וּמַשְׁלִיךְ", "לְתוֹךְ", "יָדָהּ", "יְכוֹלָה", "הִיא", "שֶׁתַּחֲזוֹר", "בָּהּ", "עַד", "שָׁעָה", "שֶׁיַּשְׁלִים.", "רִבִּי", "לָעְזָר", "אוֹמֵר.", "מְקוּדֶּשֶׁת", "בָרִאשׁוֹן", "וְהַשְּׁאָר", "עַל", "תְּנַאי.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "לִכְשֶׁיַּשְׁלִים.", "אָמַר", "דֵּין", "חָזַר", "בֵּיהּ", "רִבִּי", "יוֹחָנָן."]

def begins (sage : Person) (paid price : Nat) := if sage = «rabbi-elazar-b-pedat» then 1 ≤ paid else price ≤ paid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 106).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 114).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (paid price : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 109).take 5 = ["מְקוּדֶּשֶׁת", "בָרִאשׁוֹן", "וְהַשְּׁאָר", "עַל", "תְּנַאי."] ∧
     (words.drop 117).take 1 = ["לִכְשֶׁיַּשְׁלִים."]) ∧
    (0 < price → ((begins «rabbi-elazar-b-pedat» paid price ∧ ¬ begins «rabbi-yochanan-b-napacha» paid price) ↔ 0 < paid ∧ paid < price)) := by
  refine ⟨by decide, ?_⟩
  simp [begins, show «rabbi-yochanan-b-napacha» ≠ «rabbi-elazar-b-pedat» by decide]
  omega

theorem consequence (paid : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 94).take 2 = ["רִאשׁוֹן", "רִאשׁוֹן"] ∧
     (words.drop 103).take 3 = ["עַד", "שָׁעָה", "שֶׁיַּשְׁלִים."] ∧
     (words.drop 120).take 4 = ["חָזַר", "בֵּיהּ", "רִבִּי", "יוֹחָנָן."]) ∧
    (begins «rabbi-elazar-b-pedat» paid 1 ↔ begins «rabbi-yochanan-b-napacha» paid 1) := by
  refine ⟨by decide, ?_⟩
  simp [begins]

end Talmud.CoinCountProvisionalStart
