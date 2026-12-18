import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 5:3:8. For whole units with division rounded down at each step, a tenth of a tenth in the verse cited alongside Rabbi Yannai’s instruction gives the whole part of one hundredth. In the same whole-unit model a positive second separation begins at a hundred units. This is a numerical illustration, not a rule about fractions. -/
namespace Talmud.YannaiAndTheTitheOfTheTithe
open Catalog

def words : List String := ["רִבִּי", "יַנַּאי", "מְפַקֵּד", "לִקְרִיבוֹי", "כַּד", "תְּהֵיוִיָין", "חַכְרָן", "אֲרָע", "לָא", "תַחְכְּרוּן", "אֶלָּא", "מִן", "דְּחֵלוֹנַיָיא.", "וְאַף", "עַל", "גַּב", "דְּאַתְּ", "אָמַר", "אֵין", "נוֹתְנִין", "מַעֲשֵׂר", "לִכְהוּנָה", "מוֹדֶה", "שֶׁאֵין", "מוֹצִיאִין", "שֶׁלּוֹ", "מִיָּדוֹ.", "מַה", "טַעֲמָא", "כִּי", "תִקְחוּ", "מֵאֵת", "בְּנֵי", "יִשְׂרָאֵל", "אֶת", "הַמַּעֲשֵׂר", "אֲשֶׁר", "נָתַתִּי", "לָכֶם", "מֵּאִתָּם", "בְּנַחֲלַתְכֶם", "וַהֲרֵמוֹתֶם", "מִמֶּנּוּ", "אֶת", "תְּרוּמַת", "יי", "מַעֲשֵׂר", "מִן", "הַמַּעֲשֵׂר.", "מֵאֵת", "בְּנֵי", "יִשְׂרָאֵל", "אַתְּ", "מוֹצִיא", "וְאֵין", "אַתְּ", "מוֹצִיא", "מִמַּכָּרֵי", "כְהוּנָה", "וּלְוִיָיה.", "וְאַתְיָיא", "כַּיי", "דְּאָמַר", "רִבִּי", "לָעְזָר", "כִּי", "תִקְחוּ", "מֵאֵת", "בְּנֵי", "יִשְׂרָאֵל", "אֶת", "הַמַּעֲשֵׂר.", "מֵאֵת", "בְּנֵי", "יִשְׂרָאֵל", "אַתְּ", "מוֹצִיא", "וְאֵין", "אַתְּ", "מוֹצִיא", "מִן", "הַגּוֹי."]

def tenth (stock : Nat) := stock / 10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 0).take 2 = ["רִבִּי", "יַנַּאי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 63).take 2 = ["רִבִּי", "לָעְזָר"]) else
  false

theorem textualCase (n : Nat) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rabbi-yannai» = true ∧
     (words.drop 46).take 3 = ["מַעֲשֵׂר", "מִן", "הַמַּעֲשֵׂר."]) ∧
    (tenth (tenth n) = n / 100)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold tenth
  omega

theorem consequence (n : Nat) :
    (participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rabbi-yannai» = true ∧
     (words.drop 41).take 8 = ["וַהֲרֵמוֹתֶם", "מִמֶּנּוּ", "אֶת", "תְּרוּמַת", "יי", "מַעֲשֵׂר", "מִן", "הַמַּעֲשֵׂר."]) ∧
    (0 < tenth (tenth n) ↔ 100 ≤ n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold tenth
  omega

end Talmud.YannaiAndTheTitheOfTheTithe
