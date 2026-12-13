import VerifiedTalmud.Catalog
/-! 2:4:16. Rabbi Yirmeya reports Rabbi Elazar’s rule. After prayer without attention, the ruling to repeat depends on knowing that one can concentrate on the new attempt. A policy of repeating solely because attention was absent differs from the stated rule exactly when that lapse occurred but renewed attention is not assured. -/
namespace Talmud.RepeatingPrayerAndAttention
open Catalog

def words : List String := ["רִבִּי", "לִיָא", "רִבִּי", "יָסָה", "בְשֵׁם", "רִבִּי", "אָחָא", "רוּבָּא", "נִתְפַּלֵּל", "וּמָצָא", "עַצְמוֹ", "בְשׁוֹמֵעַ", "תְּפִילָּה", "חֲזָקָה", "כִּוֵּין.", "רִבִּי", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר", "נִתְפַּלֵּל", "וְלֹא", "כִוֵּין", "לִבּוֹ", "אִם", "יוֹדֵעַ", "שֶׁהוּא", "חוֹזֵר", "וּמְכַוֵּין", "אֶת", "לִבּוֹ", "יִתְפַּלֵּל", "וְאִם", "לָאו", "אַל", "יִתְפַּלֵּל.", "אָמַר", "רִבִּי", "חִיָיא", "רוּבָּא", "אֲנָא", "מִן", "יוֹמָיי", "לֹא", "כַיוְנִית", "אֶלָּא", "חַד", "זְמָן", "בָּעִי", "מְכַוְּונָה", "וְהִרְהָרִית", "בְּלִבִּי", "וְאָמְרִית", "מַאן", "עֲלֵיל", "קוֹמֵי", "מַלְכָּא", "קְדָמִי", "אַרְקַבֶּסָּה", "אִי", "רֵישׁ", "גָּלוּתָא.", "שְׁמוּאֵל", "אָמַר", "אֲנָא", "מָנִית", "אֶפְרוֹחַיָּא.", "רִבִּי", "בּוּן", "בַּר", "חִיָיא", "אָמַר", "אֲנָא", "מָנִית", "דֵּימוֹסִיָּא.", "אָמַר", "רִבִּי", "מַתַּנְיָה", "אֲנָא", "מְחַזֵּק", "טִיבוּ", "לְרֹאשִׁי", "דְּכַד", "הֲוָה", "מָטֵי", "מוֹדִים", "הוּא", "כָרַע", "מִגַּרְמֵיהּ."]

def repeatPrayer (missed canAttend : Bool) := missed && canAttend

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 15).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 18).take 2 = ["רִבִּי", "אֶלְעָזָר"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 16 = ["נִתְפַּלֵּל", "וְלֹא", "כִוֵּין", "לִבּוֹ", "אִם", "יוֹדֵעַ", "שֶׁהוּא", "חוֹזֵר", "וּמְכַוֵּין", "אֶת", "לִבּוֹ", "יִתְפַּלֵּל", "וְאִם", "לָאו", "אַל", "יִתְפַּלֵּל."]) ∧
    (repeatPrayer true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (m c : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 21).take 3 = ["וְלֹא", "כִוֵּין", "לִבּוֹ"] ∧
     (words.drop 24).take 8 = ["אִם", "יוֹדֵעַ", "שֶׁהוּא", "חוֹזֵר", "וּמְכַוֵּין", "אֶת", "לִבּוֹ", "יִתְפַּלֵּל"] ∧
     (words.drop 32).take 4 = ["וְאִם", "לָאו", "אַל", "יִתְפַּלֵּל."]) ∧
    (repeatPrayer m c ≠ m ↔ m = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases c <;> decide

end Talmud.RepeatingPrayerAndAttention
