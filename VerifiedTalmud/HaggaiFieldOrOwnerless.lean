import VerifiedTalmud.Catalog
/-! 3:1:10. Separate casual eating in the field from ownerlessness. Once the former ends, only the latter can support the modeled exemption. Compare casual eating in the field with taking the same produce inside. In the two-ground model the status changes exactly for produce still owned. -/
namespace Talmud.HaggaiFieldOrOwnerless
open Catalog

def words : List String := ["רִבִּי", "חַגַּיי", "שָׁאַל", "לַחֲבֵרַיָּא", "מַהוּ", "אָהֵן", "פָּטוּר", "דְּתַנִּינָן", "הָכָא", "אָמַר", "לֵיהּ", "מִשּׁוּם", "אוֹכֵל", "עֲרַאי", "בַּשָּׂדֶה", "וְהוּא", "פָטוּר.", "אָמַר", "לוֹן", "וָכָא", "אֲתִינָן", "מִתְנִי", "מִשׁוּם", "אוֹכֵל", "עֲרַאי", "בַּשָּׂדֶה", "וְהוּא", "פָטוּר", "אֶלָּא", "מִשּׁוּם", "הֶבְקֵר", "שֶׁכֵּן", "אִם", "הִכְנִיסוֹ", "לַבַּיִת", "פָּטוּר.", "דְּתַנֵּי", "מָצָא", "כַלְכָּלָה", "מְחוּפָּה", "בֶּעָלִין", "אֲסוּרָה", "מִשּׁוּם", "גֶּזֶל", "וְחַיֶיבֶת", "בְּמַעְשְׂרוֹת.", "אֲסוּרָה", "מִשּׁוּם", "גֶּזֶל", "מִשּׁוּם", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "סֵימָנִין.", "וְחַיָיבִין", "בְּמַעֲשֵׂר", "שֶׁעַד", "עַכְשָׁיו", "דַּעַת", "בְּעָלִים", "עָלֶיהָ.", "עַד", "הֵיכָן.", "עַד", "כְּדֵי", "שֶׁיָּכוֹל", "לִתְרוֹם", "מִן", "הַמּוּבְקָר.", "לֹא", "הָיָה", "יָכוֹל", "לִתְרוֹם", "מִן", "הַמּוּבְקָר", "עוֹשֶׂה", "אוֹתָהּ", "דָּמִים", "וְאוֹכְלָהּ."]

def exempt (ownerless fieldSnack : Bool) := ownerless || fieldSnack

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 0).take 2 = ["רִבִּי", "חַגַּיי"]) else
  false

theorem textualCase (free : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 11).take 4 = ["מִשּׁוּם", "אוֹכֵל", "עֲרַאי", "בַּשָּׂדֶה"] ∧
     (words.drop 28).take 8 = ["אֶלָּא", "מִשּׁוּם", "הֶבְקֵר", "שֶׁכֵּן", "אִם", "הִכְנִיסוֹ", "לַבַּיִת", "פָּטוּר."]) ∧
    (exempt free false = true ↔ free = true) := by
  refine ⟨by decide, ?_⟩
  cases free <;> decide

theorem consequence (free : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     (words.drop 32).take 4 = ["אִם", "הִכְנִיסוֹ", "לַבַּיִת", "פָּטוּר."] ∧
     (words.drop 56).take 5 = ["שֶׁעַד", "עַכְשָׁיו", "דַּעַת", "בְּעָלִים", "עָלֶיהָ."]) ∧
    (exempt free true ≠ exempt free false ↔ free = false) := by
  refine ⟨by decide, ?_⟩
  cases free <;> decide

end Talmud.HaggaiFieldOrOwnerless
