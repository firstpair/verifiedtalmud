import VerifiedTalmud.Catalog
/-! 3:5:1. Result 2 is the West, 1 the East, 3 free choice and 0 the status of the villagers. Gentiles from the East put the eruv in the West, and the reverse. From both sides he may go where he wishes; from neither he is like the people of his village. -/
namespace Talmud.ConditionalEruvAgainstGentiles
open Catalog

def words : List String := ["משנה:", "מַתְנֶה", "אָדַם", "עַל", "עֵירוּבוֹ", "וְאוֹמֵר", "אִם", "בָּאוּ", "גוֹיִם", "מִן", "הַמִּזְרָח", "עֵירוּבִי", "לַמַּעֲרָב.", "וְאִם", "בָּאוּ", "מִן", "הַמַּעֲרָב", "עֵירוּבִי", "לַמִּזְרַח.", "אִם", "בָּאוּ", "מִיכָּן", "וּמִיכָּן", "לְמָקוֹם", "שֶׁאֶרְצֶה", "אֵלֵךְ.", "לֹא", "בָאוּ", "לֹא", "מִיכָּן", "וְלֹא", "מִיכָּן", "הֲרֵינִי", "כִבְנֵי", "עִירִי."]

abbrev eruvSide (fromEast fromWest : Bool) : Nat := if fromEast && fromWest then 3 else if fromEast then 2 else if fromWest then 1 else 0

theorem textualCase  :
    ((words.drop 6).take 6 = ["אִם", "בָּאוּ", "גוֹיִם", "מִן", "הַמִּזְרָח", "עֵירוּבִי"]) ∧
    (eruvSide true false = 2 ∧ eruvSide false true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 26).take 6 = ["לֹא", "בָאוּ", "לֹא", "מִיכָּן", "וְלֹא", "מִיכָּן"]) ∧
    (eruvSide true true = 3 ∧ eruvSide false false = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConditionalEruvAgainstGentiles
