import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 4:1:6. With other requirements assumed, Rabbi Yose’s live-birth qualification distinguishes Shmuel from Rabbi Elazar only where it is met. In the comparison a positive case selects Shmuel uniquely. This is conditional on the stated qualification and is not a claim about all transfers. -/
namespace Talmud.ShmuelAndTheConditionOfLiveBirth
open Catalog

def words : List String := ["שְׁמוּאֵל", "אָמַר.", "זָכִין", "בָּעוֹבָּרִין.", "רִבִּי", "לָעְזָר", "אָמַר.", "אֵין", "זָכִין", "בָּעוֹבָּרִין.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אַף", "עַל", "גַּב", "דִּשְׁמוּאֵל", "אָמַר", "זָכִין", "לָעוֹבָּרִין.", "מוֹדֵי", "הוּא", "שֶׁיָּצָא", "רֹאשּׁוֹ", "וְרוּבּוֹ", "בַחַיִים.", "דֵי", "מַתְנִיתָא", "הַחוֹלֵץ", "לִיבִמְתּוֹ", "וְנִמְצֵאת", "מְעוֹבֶּרֶת.", "כְּמָה", "דְאַתְּ", "אָמַר", "כָּאן.", "הוּא", "לְמַפְרֵעַ", "לֹא", "נָגְעָה", "בָהּ", "חֲלִיצָה.", "וְהָכָא", "בֵּ(י)ן", "הוּא", "לְמַפְרֵעַ", "וְהוּא", "שֶׁיִּזְכֶּה.", "תַּמָּן", "תַּנִּינָן.", "הָאוֹמֵר.", "אִם", "יָלְדָה", "אִשְׁתִּי", "זָכָר", "יִטּוֹל", "מָנֶה.", "יָלְדָה", "זָכָר", "נוֹטֵל", "מָנֶה.", "אִם", "נְקֵיבָה", "מָאתַיִם.", "יָלְדָה", "נְקֵיבָה", "נוֹטֶלֶת", "מָאתַיִם.", "רִבִּי", "לָעְזָר", "אָמַר.", "לֹא", "אָמְרוּ", "אֶלָּא", "בְנוֹ.", "הָא", "אַחֵר", "לֹא.", "רִבִּי", "יוֹסָה", "אָמַר.", "אֲפִילוּ", "אַחֵר.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "לָעְזָר", "וּבִלְבַד", "שְׁכִיב", "מְרַע.", "הָא", "בָרִיא", "לֹא.", "בִּלְבַד", "מְטַלְטְלִין.", "הָא", "קַרְקָעוֹת", "לֹא.", "מַתְנִיתָא", "פְלִיגָא", "עַל", "רִבִּי", "לָעְזָר.", "גֵּר", "שֶׁמֵּת", "וּבִיזְבְּזוּ", "יִשְׂרָאֵל", "אֶת", "נְכָסָיו.", "וְנוֹדַע", "שֶׁיֵּשׁ", "לוֹ", "בֵן", "בִּמְדִינַת", "הַיָּם", "אוֹ", "שֶׁהָיְתָה", "עִיבְּרָה.", "הַכֹּל", "חַיָיבִין", "לְהַחֲזִיר.", "מַה", "עָבַד", "לָהּ", "רִבִּי", "לָעְזָר.", "שַׁנְיָיא", "הִיא", "הָכָא", "שֶׁהוּא", "בְנוֹ.", "וְסֵיפָא", "פְלִיגָא", "עַל", "שְׁמוּאֵל", "מִן", "הָדָא", "דְרִבִּי", "יוֹסָה.", "הֶחֱזִירוּ", "הַכֹּל.", "אַחַר", "כָּךְ", "מֵת", "הַבֵּן", "אוֹ", "שֶׁהִפִּילָה.", "כָּל", "הַקּוֹדֵם", "בָּאַחֲרוֹנָה", "זָכָה.", "בָּרִאשׁוֹנָה", "לֹא", "זָכָה.", "אֲפִילוּ", "בָּרִאשׁוֹנָה", "לֹא", "יִזְכֶּה.", "לֹא", "כֵן", "אָמַר", "רִבִּי", "יוֹסֵה.", "אַף", "עַל", "גַּב", "דִּשְׁמוּאֵל", "אָמַר.", "זָכִין", "לָעוֹבָּרִין.", "מוֹדֵי", "וְהוּא", "שֶׁיָּצָא", "רֹאשׁוֹ", "וְרוּבּוֹ", "בַחַיִים.", "הֲרֵי", "אֵינוֹ", "בֶּן", "קַיָימָה.", "אָמַר", "רִבִּי", "יִצְחָק", "בַּר", "אֶלְעָזָר.", "מִשּׁוּם", "יִיאוּשׁ.", "רַבָּנִן", "דְּקַיסָרִין", "רִבִּי", "חִיָיה", "בַּר", "וָוא", "בְשֵׁם", "רִבִּי", "אַבָּא", "בַּר", "נָתָן.", "חָזַר", "בָּהּ", "רִבִּי", "נָתָן.", "מִן", "מַתְנִיתָא.", "אִם", "זָכָר", "מָנֶה.", "אִם", "נְקֵיבָה", "מָאתַיִם.", "וּנְקֵיבָה", "גַבָּהּ", "לֹא", "בְעִנְיָין", "כְּאַחֵר", "הוּא.", "תַּנֵּי", "בַּר", "קַפָּרָא.", "בֶּן", "יוֹמוֹ", "זָכִין", "לוֹ."]

def possible (p : Person) (live : Bool) := p = «shmuel-(amora)» ∧ live = true

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 1 = ["שְׁמוּאֵל"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 4).take 2 = ["רִבִּי", "לָעְזָר"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 11).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yitzhak-b-elazar» then decide ((words.drop 181).take 4 = ["רִבִּי", "יִצְחָק", "בַּר", "אֶלְעָזָר."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 189).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "וָוא"]) else
  if p = «rabbi-abba-bar-natan» then decide ((words.drop 194).take 4 = ["רִבִּי", "אַבָּא", "בַּר", "נָתָן."]) else
  if p = «natan-transfer-benefits» then decide ((words.drop 200).take 2 = ["רִבִּי", "נָתָן."]) else
  if p = «bar-kappara» then decide ((words.drop 217).take 2 = ["בַּר", "קַפָּרָא."]) else
  false

theorem textualCase (live : Bool) :
    (participant «rabbi-yitzhak-b-elazar» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-abba-bar-natan» = true ∧
     participant «natan-transfer-benefits» = true ∧
     participant «bar-kappara» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 0).take 10 = ["שְׁמוּאֵל", "אָמַר.", "זָכִין", "בָּעוֹבָּרִין.", "רִבִּי", "לָעְזָר", "אָמַר.", "אֵין", "זָכִין", "בָּעוֹבָּרִין."] ∧
     (words.drop 20).take 6 = ["מוֹדֵי", "הוּא", "שֶׁיָּצָא", "רֹאשּׁוֹ", "וְרוּבּוֹ", "בַחַיִים."]) ∧
    ((possible «shmuel-(amora)» live ↔ possible «rabbi-elazar-b-pedat» live) ↔ live = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases live <;> simp [possible] <;> decide

theorem consequence (p q : Person) (l : Bool) :
    (participant «rabbi-yitzhak-b-elazar» = true ∧
     participant «rabbi-chiyya-b-abba» = true ∧
     participant «rabbi-abba-bar-natan» = true ∧
     participant «natan-transfer-benefits» = true ∧
     participant «bar-kappara» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 13).take 7 = ["אַף", "עַל", "גַּב", "דִּשְׁמוּאֵל", "אָמַר", "זָכִין", "לָעוֹבָּרִין."] ∧
     (words.drop 46).take 2 = ["וְהוּא", "שֶׁיִּזְכֶּה."]) ∧
    (possible p l → possible q l → p = q ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,h⟩ ⟨rfl,_⟩
  exact ⟨rfl,h⟩

end Talmud.ShmuelAndTheConditionOfLiveBirth
