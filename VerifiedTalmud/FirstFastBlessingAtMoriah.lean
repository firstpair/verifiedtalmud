import VerifiedTalmud.Catalog
/-! 2:4:1. Read the person and place together after the direct object marker. Take the last two words and restore their reading order. -/
namespace Talmud.FirstFastBlessingAtMoriah
open Catalog

def words : List String := ["משנה:", "עַל", "הָרִאשׁוֹנָה", "הוּא", "אוֹמֵר", "מִי", "שֶׁעָנָה", "אֶת", "אַבְרָהָם", "אָבִינוּ", "בְּהַר", "הַמּוֹרִיָּה", "הוּא", "יַעֲנֶה", "אֶתְכֶם", "וְיִשְׁמַע", "בְּקוֹל", "צַעֲקַתְכֶם", "בַּיּוֹם", "הַזֶּה.", "בָּרוּךְ", "אַתָּה", "ה׳", "גּוֹאֵל", "יִשְׂרָאֵל."]

abbrev invocation := (words.drop 8).take 4
abbrev closing := words.reverse.take 2

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 8).take 2 = ["אַבְרָהָם", "אָבִינוּ"]) else
  false

theorem textualCase  :
    (inPassage «abraham» = true ∧
     (words.drop 1).take 11 = ["עַל", "הָרִאשׁוֹנָה", "הוּא", "אוֹמֵר", "מִי", "שֶׁעָנָה", "אֶת", "אַבְרָהָם", "אָבִינוּ", "בְּהַר", "הַמּוֹרִיָּה"]) ∧
    (invocation = ["אַבְרָהָם","אָבִינוּ","בְּהַר","הַמּוֹרִיָּה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abraham» = true ∧
     (words.drop 20).take 5 = ["בָּרוּךְ", "אַתָּה", "ה׳", "גּוֹאֵל", "יִשְׂרָאֵל."]) ∧
    (closing.reverse = ["גּוֹאֵל","יִשְׂרָאֵל."]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstFastBlessingAtMoriah
