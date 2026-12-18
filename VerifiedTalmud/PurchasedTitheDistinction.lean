import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 2:4:8. Yehuda resists extending redemption from impure second tithe to an impure purchase with tithe money by distinguishing prior redeemability.
MODEL: Compare a bare analogy with one requiring the clean distant redemption precedent. Test only this argument.
-/
namespace Talmud.PurchasedTitheDistinction
open Catalog

def test (v : Person) (strict impure cleanPrecedent : Prop) := v=«rabbi-yehudah-b-ilai» ∧ impure ∧ (strict → cleanPrecedent)

def attribution8 : List String := ["יָכוֹל", "יֵצְאוּ", "יְדֵי", "חוֹבָתָן", "בַּבִּיכּוּרִים.", "תַּלְמוּד", "לוֹמַר", "בְּכֹל", "מוֹשְׁבוֹתֵיכֶם", "תֹּאכְלוּ", "מַצּוֹת.", "מַצָּה", "הַנֶּאֱכֶלֶת", "בְּכָל", "מוֹשָׁב.", "יָצְאוּ", "הַבִּיכּוּרִים", "שֶׁאֵינָן", "נֶאֱכָלִין", "בְּכָל", "מוֹשָׁב.", "הָתִיבוּן.", "הֲרֵי", "מַעֲשֵׂר", "שֵׂינִי", "הֲרֵי", "אֵינוֹ", "נֶאֱכָל", "בְּכָל", "מוֹשָׁב.", "רָאוּי", "הוּא", "לְהִיפָּדוֹת", "וּלְהֵיאָכֵל", "בְּכָל", "מוֹשָׁב.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָעֵי.", "(מֵעַתָּה)", "הַלָּקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר", "שֶׁנִּיטְמָא", "כְרִבִּי", "יוּדָה", "[מָהוּ.", "דְּתַנֵּי.", "לָקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר", "שֶׁנִּטְמָא", "יִפָּדֶה.", "רִבִּי", "יְהוּדָה", "אוֹמֵר.", "יִקָּבֵר.", "אָמְרוּ", "לוֹ", "לְרִבִּי", "יוּדָא.", "מָה", "אִם", "מַעֲשֵׂר", "שֵׁנִי", "עַצְמוֹ", "שֶׁנִּטְמָא", "הֲרֵי", "הוּא", "נִפְדֶּה.", "הַלָּקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר", "שֶׁנִּטְמָא", "אֵינוֹ", "דִין", "שֶׁיִּפָּדֶה.", "אָמַר", "לָהֶן.", "לֹא.", "אִם", "אֲמַרְתֶּם", "בְמַעֲשֵׂר", "שֵׁנִי.", "שֶׁכֵּן", "הוּא", "נִפְדֶּה", "טָהוֹר", "בְּרִיחוּק", "מָקוֹם.", "תֹּאמְרוּ", "בַלָּקוּחַ", "בְּכֶסֶף", "מַעֲשֵׂר.", "שֶׁאֵינוֹ", "נִפְדֶּה", "טָהוֹר", "בְּרִחוּק", "מָקוֹם.]", "הוֹאִיל", "וְאֵינוֹ", "רָאוּי", "לְהִיפָּדוֹת", "וְלֵיאָכֵל", "בְּכָל", "מוּשָׁב", "אֵין", "יוֹצְאִין", "בּוֹ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בָּעֵי.", "מֵעַתָּה", "חַלַּת", "עִיסַּת", "מַעֲשֵׂר", "שֵׂינִי", "בִירוּשָׁלִַם.", "הוֹאִיל", "וְאֵינָהּ", "רָאוּיָה", "לְהִיפָּדוֹת", "וּלְהֵיאָכֵל", "בְּכָל", "מוֹשָׁב", "אֵין", "יוֹצְאִין", "בָּהּ."]

def participant (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((attribution8.drop 36).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution8.drop 111).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem criterion (i c : Prop) :
    (participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    (test «rabbi-yehudah-b-ilai» False i c ∧ ¬test «rabbi-yehudah-b-ilai» True i c ↔ i ∧ ¬c) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (i c : Prop) :
    (participant «rebbi-abun-b-rebbi-hiyya» = true ∧
     participant «rabbi-shimon-b-lakish» = true) ∧
    ((test «rabbi-yehudah-b-ilai» False i c ↔ test «rabbi-yehudah-b-ilai» True i c) ↔ (i → c)) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.PurchasedTitheDistinction
