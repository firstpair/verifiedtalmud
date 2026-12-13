import VerifiedTalmud.Catalog
/-! 7:5:7. Within one seven-year cycle, Rabbi Yose’s distinction separates the third and sixth years from the only year that lacks both second tithe and poor tithe. Shmuel bar Abba’s proposed comparison relies only on absence of second tithe. Within the cycle it selects two additional years before the sabbatical year, precisely those with poor tithe. -/
namespace Talmud.YoseAndTheSeventhYearException
open Catalog

def words : List String := ["שְׁמוּאֵל", "בַּר", "אַבָּא", "בְּעִי", "הָא", "בֵית", "שַׁמַּאי", "אָמַר", "לֹא", "לָמְדוּ", "נֶטַע", "רְבָעִי", "אֶלָּא", "מִמַּעֲשֵׂר", "שֵׁנִי", "כְּמַה", "דְתֵימַר", "אֵין", "מַעֲשֵׂר", "שֵׁנִי", "בִשְׁבִיעִית.", "וְדִכְוָותָהּ", "אֵין", "נֶטַע", "רְבָעִי", "בִשְׁבִיעִית.", "וְדִכְוָותָהּ", "שְׁלִישִׁית", "וְשִׁישִּׁית", "הוֹאִיל", "וְאֵין", "בָּהֶן", "מַעֲשֵׂר", "שֵׁנִי", "לֹא", "יְהֵא", "בָהֶן", "נֶטַע", "רְבָעִי.", "אָמַר", "רִבִּי", "יוֹסֵי", "שְׁלִישִׁית", "וְשִׁישִּׁית", "אַף", "עַל", "פִּי", "שֶׁאֵין", "בָּהֶן", "מַעֲשֵׂר", "שֵׁנִי", "יֵשׁ", "בָּהֶן", "מַעֲשֵׂר", "עָנִי.", "שְׁבִיעִית", "אֵין", "בָּהּ", "מַעֲשֵׂר", "כָּל", "עִיקָּר."]

def poor (y : Nat) := y = 3 ∨ y = 6
def second (y : Nat) := y = 1 ∨ y = 2 ∨ y = 4 ∨ y = 5

def inPassage (p : Person) : Bool :=
  if p = «rav-shmuel-b-abba» then decide ((words.drop 0).take 3 = ["שְׁמוּאֵל", "בַּר", "אַבָּא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 40).take 2 = ["רִבִּי", "יוֹסֵי"]) else
  false

theorem textualCase (y : Nat) :
    (inPassage «rav-shmuel-b-abba» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 42).take 13 = ["שְׁלִישִׁית", "וְשִׁישִּׁית", "אַף", "עַל", "פִּי", "שֶׁאֵין", "בָּהֶן", "מַעֲשֵׂר", "שֵׁנִי", "יֵשׁ", "בָּהֶן", "מַעֲשֵׂר", "עָנִי."] ∧
     (words.drop 55).take 6 = ["שְׁבִיעִית", "אֵין", "בָּהּ", "מַעֲשֵׂר", "כָּל", "עִיקָּר."]) ∧
    (1 ≤ y → y ≤ 7 → ((¬ second y ∧ ¬ poor y) ↔ y = 7)) := by
  refine ⟨by decide, ?_⟩
  unfold poor second
  omega

theorem consequence (y : Nat) :
    (inPassage «rav-shmuel-b-abba» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 26).take 8 = ["וְדִכְוָותָהּ", "שְׁלִישִׁית", "וְשִׁישִּׁית", "הוֹאִיל", "וְאֵין", "בָּהֶן", "מַעֲשֵׂר", "שֵׁנִי"] ∧
     (words.drop 51).take 4 = ["יֵשׁ", "בָּהֶן", "מַעֲשֵׂר", "עָנִי."]) ∧
    (1 ≤ y → y ≤ 7 → ((¬ second y ∧ y ≠ 7) ↔ poor y)) := by
  refine ⟨by decide, ?_⟩
  unfold poor second
  omega

end Talmud.YoseAndTheSeventhYearException
