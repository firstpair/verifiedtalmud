import VerifiedTalmud.Catalog
/-! 3:2:4. The cumulative loss in the two examples and the distinction between possession and payment. -/
namespace Talmud.OneSplinterRepeated
open Catalog

def words : List String := ["כֵּיצַד", "הוּא", "עוֹשֶׂה", "נוֹטֵל", "מִן", "הָעֶלְיוֹן", "וּמְתַקֵּין.", "וְאֵינוֹ", "אָסוּר", "מִשּׁוּם", "גֶּזֶל.", "כְּהָדָא", "רִבִּי", "שִׁמְעוֹן", "בַּר", "כַּהֲנָא", "הֲוָה", "מַסְמִיךְ", "לְרִבִּי", "לִעֶזֶר", "עָבְרוּן", "עַל", "חַד", "כֶּרֶם.", "אָמַר", "לֵיהּ", "אַיְיתִי", "לִי", "חַד", "קִיסֵּם", "מֵיחֲצַד", "שִׁינָּיי.", "חָזַר", "וְאָמַר", "לֵיהּ", "לֹא", "תֵּיתִי", "לִי", "כְּלוּם", "אָמַר", "דְּאִין", "אַייתֵי", "כָּל", "בַּר", "נַשׁ", "וּבַר", "נַשׁ", "מֵיעֲבַד", "כֵּן", "הָא", "אָזִיל", "סְיָיגָא", "דְּגוּבְרָא.", "רִבִּי", "חַגַּיי", "הֲוָה", "מִיסְמַךְ", "לְרִבִּי", "זְעִירָא", "עָבַר", "חַד", "טָעִין", "חַד", "מֵיבַל", "דְּקִיסִּין.", "אָמַר", "לֵיהּ", "אַיְיתִי", "לִי", "חַד", "קִיסֵּם", "נֵיחֲצִי", "שִׁינָּיי.", "חָזַר", "וְאָמַר", "לֵיהּ", "לֹא", "תֵּיתִי", "לִי", "כְּלוּם", "דְּאִין", "אָתֵי", "כָּל", "בַּר", "נַשׁ", "וּבַר", "נַשׁ", "מֵיעֲבַד", "כֵּן", "הָא", "אָזֵילָא", "מִיבְלָא", "דְּגוּבְרָא.", "לָא", "רִבִּי", "זְעִירָא", "כָשֵׁר", "כָּל", "כֵּן.", "אֶלָּא", "מִילִּין", "דְּיֹיצְרָן", "שָׁמַע", "לָן", "נֵיעַבְדִּינָן.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "כֵּיוָן", "שֶׁמָּשַׁךְ", "קָנָה", "לֹא", "הָיָה", "חָסֵר", "אֶלָּא", "מִמְנֵי", "לֵיהּ.", "כֵּיצַד", "הוּא", "עוֹשֶׂה", "נוֹתֵן", "דְּמֵי", "אַחַת", "מֵהֶן", "וּמְתַקֵּן."]

def left (stock people : Nat) := stock - people
def ledger (drawn paid : Bool) := (drawn, drawn && !paid)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 53).take 2 = ["רִבִּי", "חַגַּיי"]) else
  if p = «rav-zera» then decide ((words.drop 94).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 108).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-abahu» then decide ((words.drop 105).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  false

theorem depletion (n k : Nat) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 49).take 4 = ["הָא", "אָזִיל", "סְיָיגָא", "דְּגוּבְרָא."] ∧
     (words.drop 89).take 4 = ["הָא", "אָזֵילָא", "מִיבְלָא", "דְּגוּבְרָא."]) ∧
    (left n k = 0 ↔ n ≤ k) := by
  refine ⟨by decide, ?_⟩
  unfold left
  omega

theorem outstanding (drawn paid : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 110).take 9 = ["כֵּיוָן", "שֶׁמָּשַׁךְ", "קָנָה", "לֹא", "הָיָה", "חָסֵר", "אֶלָּא", "מִמְנֵי", "לֵיהּ."]) ∧
    (ledger drawn paid = (true, true) ↔ drawn = true ∧ paid = false) := by
  refine ⟨by decide, ?_⟩
  cases drawn <;> cases paid <;> decide

end Talmud.OneSplinterRepeated
