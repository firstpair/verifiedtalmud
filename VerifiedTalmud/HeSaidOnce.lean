import VerifiedTalmud.Catalog
/-! 1:3:3. The flag says whether he said “once”. He said “once”. -/
namespace Talmud.HeSaidOnce
open Catalog

def words : List String := ["תַּמָּן", "תַּנִינָן.", "הָאוֹמֵר.", "הֲרֵינִי", "נָזִיר", "מִיכָּן", "וְעַד", "מָקוֹם", "פְּלוֹנִי.", "וָכָא", "הוּא", "אָמַר", "אָכֵין.", "שַׁנְיָיא", "הִיא", "דָּמַר.", "אַחַת."]

abbrev single2820 (saidOnce : Bool) : Bool := saidOnce

theorem textualCase  :
    ((words.drop 2).take 7 = ["הָאוֹמֵר.", "הֲרֵינִי", "נָזִיר", "מִיכָּן", "וְעַד", "מָקוֹם", "פְּלוֹנִי."]) ∧
    (single2820 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["שַׁנְיָיא", "הִיא", "דָּמַר.", "אַחַת."]) ∧
    (single2820 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeSaidOnce
