import VerifiedTalmud.Catalog
/-! 133b:14–17. Four: the firstborn, the first fruits, the portion of the thanks offering together with the nazirite’s ram, and the hides of offerings. Five items, one pair counted as one. Because they are alike, not because they are one gift. Counted apart they would make five. The misled reader of the list, named in the English as Ḥiyya bar Rav, is not named in these lines. -/
namespace Talmud.FourGiftsEatenInJerusalem
open Catalog

def paragraph14 : List String := ["וארבע", "בירושלים", "הבכורה", "והבכורים", "ומורם", "מן", "התודה", "ומאיל", "נזיר", "ועורות", "קדשים"]
def paragraph15 : List String := ["ועשר", "בגבולים", "תרומה", "ותרומת", "מעשר", "וחלה", "וראשית", "הגז", "ומתנות", "ופדיון", "הבן", "ופדיון", "פטר", "חמור"]
def paragraph16 : List String := ["ושדה", "אחוזה", "ושדה", "חרמים", "וגזל", "הגר"]
def paragraph17 : List String := ["הוא", "סבר", "מדקא", "חשיב", "להו", "למתנות", "בחדא", "חדא", "נינהו", "ולא", "היא", "אטו", "מורם", "מתודה", "ואיל", "נזיר", "דקא", "חשיב", "להו", "כחדא", "משום", "דחדא", "נינהו", "אלא", "כיון", "דדמיין", "להדדי", "חשיב", "להו", "כחדא", "ה\"נ", "כיון", "דדמיין", "להדדי", "חשיב", "להו", "כחדא"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16 ++ paragraph17
abbrev countedGifts (items similarPairs : Nat) : Nat := items - similarPairs

theorem textualCase  :
    ((words.drop 0).take 2 = ["וארבע", "בירושלים"]) ∧
    (countedGifts 5 1 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 55).take 6 = ["כיון", "דדמיין", "להדדי", "חשיב", "להו", "כחדא"]) ∧
    (countedGifts 5 0 = 5 ∧ countedGifts 5 1 + 1 = countedGifts 5 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FourGiftsEatenInJerusalem
