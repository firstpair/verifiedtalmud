import VerifiedTalmud.Catalog
/-! 2:4:5. The list names six junctions where the last letter of one word and the first of the next must be pronounced separately; the definition records them in the order given. A further tradition adds “asher nishba” to the six phrases. The two Sages of this tradition are left unnamed because several catalog persons share each name. -/
namespace Talmud.SixPhrasesNeedingCareInShema
open Catalog

def words : List String := ["אֵלּוּ", "צָרִיךְ", "דִּיקְדּוּק.", "עַל", "לְבָבְךָ.", "עַל", "לְבַבְכֶם.", "עֵשֶׂב", "בְּשָׂדְךָ.", "וַאֲבַדְתֶּם", "מְהֵרָה.", "הַכָּנָף", "פְּתִיל.", "אֶתְכֶם", "מֵאֶרֶץ.", "רִבִּי", "חֲנִינָא", "בְשֵׁם", "רִבִּי", "אָחָא", "אֲשֶׁר", "נִשְׁבַּע", "יי."]

abbrev carefulPhrases : List String := ["על לבבך", "על לבבכם", "עשב בשדך", "ואבדתם מהרה", "הכנף פתיל", "אתכם מארץ"]
abbrev withAddition : List String := carefulPhrases ++ ["אשר נשבע"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["אֵלּוּ", "צָרִיךְ", "דִּיקְדּוּק."]) ∧
    (carefulPhrases.length = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["בְשֵׁם", "רִבִּי", "אָחָא", "אֲשֶׁר", "נִשְׁבַּע", "יי."]) ∧
    (withAddition.length = carefulPhrases.length + 1 ∧ withAddition.getLast? = some "אשר נשבע") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SixPhrasesNeedingCareInShema
