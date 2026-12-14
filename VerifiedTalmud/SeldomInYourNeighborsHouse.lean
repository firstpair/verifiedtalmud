import VerifiedTalmud.Catalog
/-! 7a:13–15. The flags mark an appearance with an offering and that Rabbi Yoḥanan’s view is followed. For him only the appearance itself is unlimited; with offerings there is a limit. For Reish Lakish even offerings have none. The flags mark sin or guilt offerings and burnt or peace offerings. Be sparing only with sin and guilt offerings. -/
namespace Talmud.SeldomInYourNeighborsHouse
open Catalog

def paragraph13 : List String := ["רבי", "יוחנן", "דאמר", "ראיית", "פנים", "בעזרה", "ראיית", "פנים", "הוא", "דאין", "לה", "שיעור", "הא", "לקרבן", "יש", "לה", "שיעור", "וריש", "לקיש", "אמר", "ראיית", "פנים", "בקרבן", "דאפילו", "קרבן", "נמי", "אין", "לו", "שיעור"]
def paragraph14 : List String := ["איתיביה", "(משלי", "כה,", "יז)", "הוקר", "רגלך", "מבית", "רעך", "התם", "בחטאות", "ואשמות"]
def paragraph15 : List String := ["כדרבי", "לוי", "דרבי", "לוי", "רמי", "כתיב", "הוקר", "רגלך", "מבית", "רעך", "וכתיב", "(תהלים", "סו,", "יג)", "אבא", "ביתך", "בעולות", "לא", "קשיא", "כאן", "בחטאות", "ואשמות", "כאן", "בעולות", "ושלמים"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev hasLimit (withOffering yohananView : Bool) : Bool := withOffering && yohananView
abbrev seldom (sinOrGuilt burntOrPeace : Bool) : Bool := sinOrGuilt && !burntOrPeace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["רבי", "יוחנן", "דאמר"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 17).take 3 = ["וריש", "לקיש", "אמר"]) else
  if p = «rabbi-levi» then decide ((words.drop 40).take 3 = ["כדרבי", "לוי", "דרבי"]) else
  false

theorem textualCase (o y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 12).take 5 = ["הא", "לקרבן", "יש", "לה", "שיעור"]) ∧
    (hasLimit o y = true ↔ o = true ∧ y = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases y <;> decide

theorem consequence (s b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-levi» = true ∧
     (words.drop 59).take 5 = ["כאן", "בחטאות", "ואשמות", "כאן", "בעולות"]) ∧
    (seldom s b = true ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.SeldomInYourNeighborsHouse
