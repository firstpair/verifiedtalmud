import VerifiedTalmud.Catalog
/-! 9:2:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.TwoReleaseClauses
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "מָנָא.", "וּבִלְחוּד", "דְּלָא", "יֵימַר.", "וְדִין.", "רִבִּי", "מָנָא", "בָּעֵי.", "הֲרֵי", "אַתְּ", "בִּרְשׁוּת", "עַצְמָךְ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "צָרִיךְ", "שֶׁיֹּאמַר.", "הֲרֵי", "אַתְּ", "בֶּן", "חוֹרִין.", "הֲרֵי", "אַתְּ", "שֶׁלְּעַצְמָךְ.", "מַתְנִיתָא", "אָמְרָה", "כֵן.", "הֲרֵי", "אַתָּה", "בֶּן", "חוֹרִין", "הֲרֵי", "אַתָּה", "שֶׁלְּעַצְמָךְ."]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rebbi-yose-b-rebbu-abun» then atWords ["יוֹסֵי", "בֵּירִבִּי", "בּוּן."] else
  []

theorem declaration :
    witness «rebbi-yose-b-rebbu-abun» = [16] ∧
    atWords ["הֲרֵי", "אַתְּ", "בֶּן", "חוֹרִין."] = [21] ∧
    atWords ["הֲרֵי", "אַתְּ", "שֶׁלְּעַצְמָךְ."] = [25] := by decide

theorem parallel :
    witness «rebbi-yose-b-rebbu-abun» = [16] ∧
    atWords ["מַתְנִיתָא", "אָמְרָה", "כֵן."] = [28] ∧
    atWords ["הֲרֵי", "אַתָּה"] = [31, 35] := by decide

end Talmud.TwoReleaseClauses
