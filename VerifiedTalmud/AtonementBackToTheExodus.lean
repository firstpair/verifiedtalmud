import VerifiedTalmud.Catalog
/-! 9:6:4. The first flag marks that it is worthy to atone, the second the reach back to the Exodus. It is worthy to atone all the way back to the Exodus. Rebbi Phineas (rabbi-pinchas) is written “פינחס.” with a stop, which the word check cannot match, so he is left unnamed. Without that worth the atonement reaches nothing, whatever the span. -/
namespace Talmud.AtonementBackToTheExodus
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "פִּינחָס.", "כְּדַיי", "הִיא", "שֶׁתְּכַפֵּר", "עַד", "יְצִיאַת", "מִצְרַיִם."]

abbrev covers (worthy fromExodus : Bool) : Bool := worthy && fromExodus

theorem textualCase  :
    ((words.drop 3).take 5 = ["כְּדַיי", "הִיא", "שֶׁתְּכַפֵּר", "עַד", "יְצִיאַת"]) ∧
    (covers true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 0).take 2 = ["אָמַר", "רִבִּי"]) ∧
    (covers false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AtonementBackToTheExodus
