import VerifiedTalmud.Catalog
/-! 1:1:18. A window four by four (cubits, as the English reads) where slaves sit and fan their masters is liable; the flag marks that it is used in that way. A smaller opening is not a room. The flags mark that the coops are stacked and that they are entered as dwellings (one steps on the lower doorstep). The rule is stated for stacked coops; Rebbi Yose and Rebbi Ilai are left unnamed because the passage does not settle which Rebbi Yose and Rebbi Ilai are meant. -/
namespace Talmud.WindowFourByFourNeedsAMezuzah
open Catalog

def words : List String := ["חוּלְדַּת", "הַמּוּלִים", "חַיֶיבֶת", "בִּמְזוּזָה.", "חֲלוֹן", "שֶׁהוּא", "אַרְבַּע", "עַל", "אַרְבַּע", "שֶׁעֲבָדִים", "יוֹשְׁבִין", "שָׁם", "וּמֵנִיפִין", "לְרִבּוֹנֵיהֶם", "חַיָיבִין", "בִּמְזוּזָה.", "לוּלִים", "אֵילּוּ", "עַל", "גַּב", "אִילּוּ", "חַיָיבִין", "בִּמְזוּזָה.", "הֵן", "דּוּ", "דָרַס", "אַסְקוּפְּתָּא", "אֲרָעִיָיתָא.", "רִבִּי", "יוֹסֵה", "הֲוָה", "מִצְטָעֵר", "דְּלָא", "חֲמָא", "לוּלָא", "דְרִבִּי", "אִילַיי", "דַּהֲוָה", "עֲבִיד", "מִן", "דַּעְתּוֹן", "דְּכָל", "רַבָּנִן."]

abbrev needsMezuzah (side : Nat) (inhabited : Bool) : Bool := decide (4 ≤ side) && inhabited
abbrev coopsLiable (stacked usedAsDwelling : Bool) : Bool := stacked && usedAsDwelling

theorem textualCase (u : Bool) :
    ((words.drop 4).take 5 = ["חֲלוֹן", "שֶׁהוּא", "אַרְבַּע", "עַל", "אַרְבַּע"]) ∧
    (needsMezuzah 4 u = true ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (d : Bool) :
    ((words.drop 16).take 6 = ["לוּלִים", "אֵילּוּ", "עַל", "גַּב", "אִילּוּ", "חַיָיבִין"]) ∧
    (coopsLiable true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WindowFourByFourNeedsAMezuzah
