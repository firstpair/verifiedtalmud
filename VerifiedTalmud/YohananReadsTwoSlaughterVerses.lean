import VerifiedTalmud.Catalog
/-! 5:4:11. In Rabbi Yoḥanan’s explanation of Rabbi Shimon, the Passover offering belongs to the fourteenth and the other sacrifices to the intermediate days. Each assignment pairs one class with one occasion. For sacrifices other than the Passover offering, the explanation extends the rule exactly to the intermediate days, where the cited restrictions on possession apply. -/
namespace Talmud.YohananReadsTwoSlaughterVerses
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "טַעֲמָא", "דְרִבִּי", "שִׁמְעוֹן.", "כָּתוּב", "אֶחָד", "אוֹמֵר.", "לֹא", "תִשְׁחַט", "עַל", "חָמֵץ", "דַּם", "זִבְחִי.", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "לֹא", "תִזְבַּח", "עַל", "חָמֵץ", "דַּם", "זִבְחִי.", "אֶחָד", "הַפֶּסַח", "בְּאַרְבָּעָה", "עָשָׂר.", "אֶחָד", "שְׁאָר", "כָּל", "הַזְּבָחִים", "בְּחוֹלוֹ", "שֶׁלְמוֹעֵד.", "מָה", "רָאִיתָ", "לְרַבּוֹתָן", "בְּחוֹלוֹ", "שֶׁלְמוֹעֵד", "וּלְהוֹצִיאָן", "מִן", "אַרְבָּעָה", "עָשָׂר.", "אַחַר", "שֶׁרִיבָה", "הַכָּתוּב", "מִיעֵט.", "מַרְבֶּה", "אֲנִי", "אוֹתָן", "בְּחוֹלוֹ", "שֶׁלְמוֹעֵד", "שֶׁהוּא", "בַּל", "יֵרָאֶה", "וּבַל", "יִמָּצֵא.", "וּמוֹצִיאָן", "מֵאַרְבָּעָה", "עָשָׂר", "שֶׁאֵינָן", "בַּל", "יֵרָאֶה", "וּבַל", "יִמָּצֵא.", "וָאַתְיָא", "כַיי", "דְאָמַר", "רִבִּי", "מֵאִיר.", "דְּרִבִּי", "מֵאִיר", "אָמַר.", "מִשֵּׁשׁ", "שָׁעוֹת", "וּלְמַעֲלָן", "מִדִּבְרֵיהֶן.", "אָמַר", "רִבִּי", "מָנָא.", "כְּלָהֵן", "דִּכִתִיב", "זֶבַח", "חַג", "הַפָּסַח", "אַרְבָּעָה", "עָשָׂר", "אֲנָן", "קַיָימִין."]

def applies (paschal fourteenth : Bool) := if fourteenth then paschal else !paschal

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 2 = ["דְרִבִּי", "שִׁמְעוֹן."]) else
  false

theorem textualCase (p d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 10 = ["אֶחָד", "הַפֶּסַח", "בְּאַרְבָּעָה", "עָשָׂר.", "אֶחָד", "שְׁאָר", "כָּל", "הַזְּבָחִים", "בְּחוֹלוֹ", "שֶׁלְמוֹעֵד."]) ∧
    (applies p d = true ↔ p = d) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 47).take 10 = ["מַרְבֶּה", "אֲנִי", "אוֹתָן", "בְּחוֹלוֹ", "שֶׁלְמוֹעֵד", "שֶׁהוּא", "בַּל", "יֵרָאֶה", "וּבַל", "יִמָּצֵא."] ∧
     (words.drop 57).take 8 = ["וּמוֹצִיאָן", "מֵאַרְבָּעָה", "עָשָׂר", "שֶׁאֵינָן", "בַּל", "יֵרָאֶה", "וּבַל", "יִמָּצֵא."]) ∧
    (applies false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.YohananReadsTwoSlaughterVerses
