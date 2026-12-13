import VerifiedTalmud.Catalog
/-! 5:3:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.FoundationStoneParallel
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "לָמָּה", "נִקְרָא", "שְׁמָהּ", "אֶבֶן", "שְׁתִיָיה.", "שֶׁמִּמֶּנָּה", "הוּשְׁתָּה", "הָעוֹלָם.", "תַּנֵּי", "רִבִּי", "חִיָיה.", "וְלָמָּה", "נִקְרָא", "אֶבֶן", "שְׁתִיָיה.", "שֶׁמִּמֶּנָּה", "הוּשְׁתָּה", "הָעוֹלָם.", "כָּתוּב", "מִזְמוֹר", "לְאָסָף", "אֵל", "אֱלֹהִים", "י״י", "דִּבֶּר", "וַיִּקְרָא", "אָרֶץ", "וגו׳.", "מִצִּיּוֹן", "מִכְלַל", "יוֹפִי", "אֱלֹהִים", "הוֹפִיעַ.", "וְאוֹמֵר", "הִנְנִי", "יִסַּד", "בְּצִיּוֹן", "אָבֶן", "וגו׳."]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yochanan-b-napacha» then atWords ["יוֹחָנָן."] else
  if p = «rabbi-chiyya» then atWords ["חִיָיה."] else
  []

theorem stone :
    witness «rabbi-yochanan-b-napacha» = [2] ∧
    witness «rabbi-chiyya» = [13] ∧
    atWords ["אֶבֶן", "שְׁתִיָיה."] = [6, 16] ∧
    atWords ["לָמָּה", "נִקְרָא", "שְׁמָהּ"] = [3] := by decide

theorem answer :
    witness «rabbi-yochanan-b-napacha» = [2] ∧
    witness «rabbi-chiyya» = [13] ∧
    atWords ["שֶׁמִּמֶּנָּה", "הוּשְׁתָּה", "הָעוֹלָם."] = [8, 18] ∧
    atWords ["מִצִּיּוֹן", "מִכְלַל", "יוֹפִי"] = [31] := by decide

end Talmud.FoundationStoneParallel
