import VerifiedTalmud.Catalog
/-! 2:1:17. Count the introductory five words separately. The source distinguishes upper and lower Hanuta and varies the spelling of their names. The last pair is Hamun and Mazy. Hamun here is a place in the Tyre district. -/
namespace Talmud.TheTwoHanutaEntriesInTyre
open Catalog

def words : List String := ["אֵילּוּ", "עַיָירוֹת", "אֲסוּרוֹת", "בִּתְחוּם", "צוֹר", "שצת", "וּבצת", "וּפי", "מצובה", "וחנוּתא", "עֲלִיָיתָא", "וחניתא", "תַּחְתִּיָּה", "וּבֵית", "בריא", "וראש", "מיא", "ואמון", "וּמזי."]

abbrev towns504 := words.drop 5

theorem textualCase  :
    ((words.drop 0).take 5 = ["אֵילּוּ", "עַיָירוֹת", "אֲסוּרוֹת", "בִּתְחוּם", "צוֹר"] ∧
     (words.drop 9).take 4 = ["וחנוּתא", "עֲלִיָיתָא", "וחניתא", "תַּחְתִּיָּה"]) ∧
    ((towns504.drop 4).take 4 = ["וחנוּתא","עֲלִיָיתָא","וחניתא","תַּחְתִּיָּה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 6 = ["וּבֵית", "בריא", "וראש", "מיא", "ואמון", "וּמזי."]) ∧
    (towns504.reverse.take 2 = ["וּמזי.","ואמון"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoHanutaEntriesInTyre
