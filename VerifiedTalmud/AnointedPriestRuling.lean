import VerifiedTalmud.Catalog
/-! 2:1:1. The flag says whether both erred. Exempt. -/
namespace Talmud.AnointedPriestRuling
open Catalog

def words : List String := ["משנה:", "הוֹרָה", "כֹהֵן", "מָשִׁיחַ", "לְעַצְמוֹ", "שׁוֹגֵג", "וְעָשָׂה", "שׁוֹגֵג", "מֵבִיא", "פָר.", "שׁוֹגֵג", "וְעָשָׂה", "מֵזִיד", "מֵזִיד", "וְעָשָׂה", "שׁוֹגֵג", "פָּטוּר", "שֶׁהוֹרָיַית", "כֹּהֵן", "מָשִׁיחַ", "לְעַצְמוֹ", "כְּהוֹרָיַית", "בֵּית", "דִּין", "לַצִּיבּוּר:"]

abbrev bull5708 (bothErr : Bool) : Bool := bothErr

theorem textualCase  :
    ((words.drop 1).take 9 = ["הוֹרָה", "כֹהֵן", "מָשִׁיחַ", "לְעַצְמוֹ", "שׁוֹגֵג", "וְעָשָׂה", "שׁוֹגֵג", "מֵבִיא", "פָר."]) ∧
    (bull5708 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 7 = ["שׁוֹגֵג", "וְעָשָׂה", "מֵזִיד", "מֵזִיד", "וְעָשָׂה", "שׁוֹגֵג", "פָּטוּר"]) ∧
    (bull5708 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnointedPriestRuling
