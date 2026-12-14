import VerifiedTalmud.Catalog
/-! 3:5:14–15. The flag records coercion by the authorities, as when Proclus came to Sepphoris. Rabbi Mana has a namesake and is not modeled. The flag records a conflict with the commandments spoken at Sinai. -/
namespace Talmud.KingOfKingsCommand
open Catalog

def paragraph14 : List String := ["רִבִּי", "מָנָא", "כַּד", "עָאַל", "פְּרוֹקְלָא", "בְצִיפּוֹרִי", "הוֹרֵי", "מַפְקָא", "נַחְתּוֹמַיָּא", "בְשׁוּקָא.", "רַבָּנִין", "דִּנְוֶה", "הוֹרוּ", "מֵיפֵי", "חֲמִיעַ", "בְּפִיסְחָא."]
def paragraph15 : List String := ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "אֲנִי", "פִּי", "מֶלֶךְ", "שְׁמוֹר.", "אֲנִי", "פִּי", "מֶלֶךְ", "מַלְכֵי", "הַמְּלָכִים", "אֶשְׁמוֹר.", "שֶׁאָמַר", "לִי", "בַסִּינַי", "אָנֹכִי", "יי", "אֱלֹהֶיךָ.", "וְעַל", "דִּבְרַת.", "לֹא", "יִהְיֶה", "לְךָ", "אֱלֹהִים", "אֲחֵרִים", "עַל", "פָּנָיי.", "שְׁבוּעַת", "אֱלֹהִים.", "לֹא", "תִשָּׂא", "אֶת", "שֵׁם", "יי", "אֱלֹהֶיךָ", "לַשָּׁוְא.", "בַּדָּבָר", "הַזֶּה", "נָבוֹא", "הַהוּא", "גַבְרָא", "וְהָהֵן", "כַּלְבָּא", "שְׁנֵיהֶן", "שָׁוִין."]

def words : List String := paragraph14 ++ paragraph15
abbrev allowed (coerced : Bool) := coerced
abbrev obeys (conflictsWithSinai : Bool) := !conflictsWithSinai

def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 18).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 6).take 4 = ["הוֹרֵי", "מַפְקָא", "נַחְתּוֹמַיָּא", "בְשׁוּקָא."]) ∧
    (allowed c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 25).take 6 = ["אֲנִי", "פִּי", "מֶלֶךְ", "מַלְכֵי", "הַמְּלָכִים", "אֶשְׁמוֹר."]) ∧
    (obeys c = true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.KingOfKingsCommand
