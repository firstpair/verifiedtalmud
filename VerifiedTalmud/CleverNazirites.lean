import VerifiedTalmud.Catalog
/-! 2:5:1. Each vowed to be a nazir and to pay for shaving another. If clever, each pays for the other. Each pays for himself and for another nazir. -/
namespace Talmud.CleverNazirites
open Catalog

def words : List String := ["משנה:", "הֲרֵינִי", "נָזִיר", "וְעָלַי", "לְגַלַּח", "נָזִיר", "וְשָׁמַע", "חֲבֵירוֹ", "וְאָמַר", "וַאֲנִי", "עָלַי", "לְגַלַּח", "נָזִיר", "אִם", "הָיוּ", "פִקְחִין", "מְגַלְּחִין", "זֶה", "אֶת", "זֶה", "וְאִם", "לָאו", "מְגַלְּחִין", "לִנְזִירִים", "אֲחֵרִים."]

abbrev sets2193 (clever : Bool) : Nat := if clever then 2 else 4

theorem textualCase  :
    ((words.drop 13).take 7 = ["אִם", "הָיוּ", "פִקְחִין", "מְגַלְּחִין", "זֶה", "אֶת", "זֶה"]) ∧
    (sets2193 true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 5 = ["וְאִם", "לָאו", "מְגַלְּחִין", "לִנְזִירִים", "אֲחֵרִים."]) ∧
    (sets2193 false = 2 * sets2193 true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CleverNazirites
