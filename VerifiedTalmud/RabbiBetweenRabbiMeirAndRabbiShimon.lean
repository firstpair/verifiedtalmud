import VerifiedTalmud.Catalog
/-! 84a:2–4. The first flag holds that slaughter unfit to permit the meat still counts as slaughter; the second that every animal needed setting and valuation, so a slaughtered bird cannot be redeemed. Rabbi Meir, written by abbreviation, holds both, and the blood would need covering. Rabbi takes the first rule from Rabbi Shimon and the second from Rabbi Meir, so no covering is due; Rabbi Shimon on his own would also require it. -/
namespace Talmud.RabbiBetweenRabbiMeirAndRabbiShimon
open Catalog

def paragraph2 : List String := ["וכמאן", "אי", "כר\"מ", "דאמר", "הכל", "היו", "בכלל", "העמדה", "והערכה", "האמר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"]
def paragraph3 : List String := ["אי", "כר'", "שמעון", "דאמר", "שחיטה", "שאינה", "ראויה", "לא", "שמה", "שחיטה", "האמר", "לא", "היו", "בכלל", "העמדה", "והערכה"]
def paragraph4 : List String := ["אמר", "רב", "יוסף", "רבי", "היא", "ונסיב", "לה", "אליבא", "דתנאי", "בשחיטה", "שאינה", "ראויה", "סבר", "לה", "כר'", "שמעון", "בהעמדה", "והערכה", "סבר", "לה", "כר\"מ"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev mustCover (unfitSlaughterCounts allNeedValuation : Bool) := unfitSlaughterCounts || !allNeedValuation

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 32).take 2 = ["רב", "יוסף"]) else
  if p = «rabi» then decide ((words.drop 34).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 9).take 6 = ["האמר", "שחיטה", "שאינה", "ראויה", "שמה", "שחיטה"]) ∧
    (mustCover true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 34).take 6 = ["רבי", "היא", "ונסיב", "לה", "אליבא", "דתנאי"]) ∧
    (mustCover false true = false ∧ mustCover false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RabbiBetweenRabbiMeirAndRabbiShimon
