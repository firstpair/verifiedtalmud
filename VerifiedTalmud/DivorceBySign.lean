import VerifiedTalmud.Catalog
/-! 14:1:1. The first flag says whether he became deaf-mute or insane, the second whether she became insane. He divorces as he married, so his deafness from the outset does not count as a loss. -/
namespace Talmud.DivorceBySign
open Catalog

def words : List String := ["משנה:", "חֵרֵשׁ", "שֶׁנָּשָׂא", "פִיקַּחַת", "וּפִיקֵּחַ", "שֶׁנָּשָׂא", "חֵרֶשֶׁת", "אִם", "רָצָה", "יוֹצִיא", "וְאִם", "רָצָה", "יְקַיֵים", "כְּשֵׁם", "שֶׁהוּא", "כוֹנֵס", "בִּרְמִיזָה", "כָּךְ", "הוּא", "מוֹצִיא", "בִרְמִיזָה.", "פִּיקֵּחַ", "שֶׁנָּשָׂא", "פִיקַּחַת", "וְנִתְחָרְשָׁה", "אִם", "רָצָה", "יוֹצִיא", "וְאִם", "רָצָה", "יְקַיֵים.", "נִשְׁטַתְּתָה", "לֹא", "יוֹצִיא.", "נִתְחָרַשׁ", "הוּא", "אוֹ", "נִשְׁתַּטָּה", "אֵינוֹ", "מוֹצִיא", "עוֹלָמִית."]

abbrev mayDivorce2210 (husbandLost wifeInsane : Bool) := !husbandLost && !wifeInsane

theorem textualCase (h w : Bool) :
    ((words.drop 31).take 10 = ["נִשְׁטַתְּתָה", "לֹא", "יוֹצִיא.", "נִתְחָרַשׁ", "הוּא", "אוֹ", "נִשְׁתַּטָּה", "אֵינוֹ", "מוֹצִיא", "עוֹלָמִית."]) ∧
    (mayDivorce2210 h w = true ↔ h = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence  :
    ((words.drop 13).take 8 = ["כְּשֵׁם", "שֶׁהוּא", "כוֹנֵס", "בִּרְמִיזָה", "כָּךְ", "הוּא", "מוֹצִיא", "בִרְמִיזָה."]) ∧
    (mayDivorce2210 false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DivorceBySign
