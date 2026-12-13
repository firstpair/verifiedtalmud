import VerifiedTalmud.Catalog
/-! 6:10:3. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.BurialPsalmPairs
open Catalog

def words : List String := ["וְלֹא", "עוֹד", "אֶלָּא", "הָיוּ", "קוֹבְרִין", "אוֹתָן", "בִּפְנֵי", "עַצְמָן.", "הַנִּסְקָלִין", "בַּנִּשְׂרָפִין", "וְהַנֶּהֱרָגִין", "בַּנֶּחֱנָקִין.", "הוּא", "שֶׁדָּוִד", "אוֹמֵר", "אַל", "תֶּאֱסוֹף", "עִם", "חַטָּאִים", "נַפְשִׁי.", "הַנִּסְקָלִין", "וְהַנִּשְׂרָפִין.", "וְעִם", "אַנְשֵׁי", "דָמִים", "חַיָּי.", "הַנֶּהֱרָגִין", "וְהַנֶּחֱנָקִין."]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «king-david» then atWords ["שֶׁדָּוִד"] else
  []

theorem premise :
    witness «king-david» = [13] ∧
    atWords ["אַל", "תֶּאֱסוֹף", "עִם", "חַטָּאִים", "נַפְשִׁי."] = [15] ∧
    atWords ["הַנִּסְקָלִין", "וְהַנִּשְׂרָפִין."] = [20] := by decide

theorem analysis :
    witness «king-david» = [13] ∧
    atWords ["וְעִם", "אַנְשֵׁי", "דָמִים", "חַיָּי."] = [22] ∧
    atWords ["הַנֶּהֱרָגִין", "וְהַנֶּחֱנָקִין."] = [26] := by decide

end Talmud.BurialPsalmPairs
