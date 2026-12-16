import VerifiedTalmud.Catalog
/-! 2:4:1–2. True means the commandment label. Compare secondary rabbinic restrictions with the priestly examples. Each example changes label while the two classes remain distinct. This concerns terminology alone. -/
namespace Talmud.TheReversalOfCommandmentAndHoliness
open Catalog

def paragraph1 : List String := ["משנה:", "אִיסּוּר", "מִצְוָה", "שְׁנִיּוֹת", "מִדִּבְרֵי", "סוֹפְרִים.", "אִסּוּר", "קְדוּשָּׁה", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט", "מַמְזֶרֶת", "וּנְתִינָה", "לְיִשְׂרָאֵל.", "וּבַת", "יִשְׂרָאֵל", "לְנָתִין", "וּלְמַמְזֵר."]
def paragraph2 : List String := ["הלכה:", "אִיסּוּר", "מִצְוָה", "עֲרָיוֹת", "מִדִּיבְרֵי", "סוֹפְרִים", "מִצְוָה", "מִן", "הַתּוֹרָה", "לִשְׁמוֹעַ", "אֶת", "דִּבְרֵי", "סוֹפְרִים.", "וְאִיסּוּר", "קְדוּשָּׁה.", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט.", "אֵלֶּה", "הַמִּצְוֹת.", "כָּל", "שֵׁם", "מִצְוָה", "אַחַת.", "וְקִדַּשְׁתּוֹ", "כִּי", "אֶת", "לֶחֶם", "אֱלֹהֶיךָ", "הוּא", "מַקְרִיב.", "וְאִית", "דִּמְחַלְּפִין.", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל", "גְּרוּשָׁה", "וַחֲלוּצָה", "לְכֹהֵן", "הֶדְיוֹט.", "אֵלֶּה", "הַמִּצְוֹת", "וְכָל", "שֵׁם", "מִצְוָה", "אַחַת.", "וְאִיסּוּר", "קְדוּשָּׁה.", "עֲרָיוֹת", "מִדִּבְרֵי", "סוֹפְרִים."]

def words : List String := paragraph1 ++ paragraph2
abbrev command445 (switched secondary : Bool) := switched != secondary

theorem textualCase (s : Bool) :
    ((words.drop 1).take 5 = ["אִיסּוּר", "מִצְוָה", "שְׁנִיּוֹת", "מִדִּבְרֵי", "סוֹפְרִים."] ∧
     (words.drop 6).take 5 = ["אִסּוּר", "קְדוּשָּׁה", "אַלְמָנָה", "לְכֹהֵן", "גָּדוֹל"]) ∧
    (command445 false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 57).take 2 = ["וְאִית", "דִּמְחַלְּפִין."] ∧
     (words.drop 72).take 5 = ["וְאִיסּוּר", "קְדוּשָּׁה.", "עֲרָיוֹת", "מִדִּבְרֵי", "סוֹפְרִים."]) ∧
    (command445 true s ≠ command445 false s ∧ command445 true s ≠ command445 true (!s)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheReversalOfCommandmentAndHoliness
