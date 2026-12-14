import VerifiedTalmud.Catalog
/-! 8:6:3–4. A true flag marks thick glass, a false flag sharp glass. The assignment of each measure follows the order of the paragraph and is an editorial reading. A true flag means the bird feels the pebble thrown behind it. -/
namespace Talmud.GlassAndPebbleMeasures
open Catalog

def paragraph3 : List String := ["זְכוּכִית", "כְּדֵי", "לִגְרוֹד", "בָּהּ", "רֹאשׁ", "הַכַּרְכִּד.", "תַּמָּן", "תַּנֵּי.", "וְשֶׁלִּזְכוּכִית", "כְּדֵי", "לָצוּק", "בְּתוֹכָהּ", "שֶׁמֶן.", "וְהָכָא", "אַתְּ", "אָמַר", "הָכֵין.", "רִבִּי", "אָחָא", "רִבִּי", "מַיְישָׁא", "רִבִּי", "כֹהֵן", "בְּשֵׁם", "רַבָּנִן", "דְּקַיְסָרִין.", "כָּאן", "בְּעָבָה.", "כָּאן", "בְּחַדָּה.", "אִית", "דְּבָעֵי", "מֵימַר.", "כָּאן", "בִּמְטַלְטֵל.", "כָּאן", "בְּמוֹצִיא."]
def paragraph4 : List String := ["צְרוֹר", "אֶבֶן", "כְּדֵי", "לִזְרוֹק", "בָּעוֹף.", "שִׁמְעוֹן", "בַּר", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כְּדֵי", "שֶׁיִּזְרוֹק", "לַאֲחוֹרֵי", "הָעוֹף", "וְיַרְגִּישׁ.", "וְדִכְוָותָהּ.", "כְּדֵי", "שֶׁיִּזְרוֹק", "לַאֲחוֹרֵי", "בְּהֵמָה", "וְתַרְגִּישׁ."]

def words : List String := paragraph3 ++ paragraph4
abbrev scrapeMeasure (thick : Bool) := thick
abbrev enough (felt : Bool) := felt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meyasha» then decide ((words.drop 20).take 1 = ["מַיְישָׁא"]) else
  if p = «rabbi-kohen» then decide ((words.drop 21).take 2 = ["רִבִּי", "כֹהֵן"]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 42).take 3 = ["שִׁמְעוֹן", "בַּר", "בָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 47).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-meyasha» = true ∧
     inPassage «rabbi-kohen» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 2 = ["כָּאן", "בְּעָבָה."] ∧
     (words.drop 28).take 2 = ["כָּאן", "בְּחַדָּה."]) ∧
    (scrapeMeasure a ≠ scrapeMeasure b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (f : Bool) :
    (inPassage «rabbi-meyasha» = true ∧
     inPassage «rabbi-kohen» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 5 = ["כְּדֵי", "שֶׁיִּזְרוֹק", "לַאֲחוֹרֵי", "הָעוֹף", "וְיַרְגִּישׁ."]) ∧
    (enough f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.GlassAndPebbleMeasures
