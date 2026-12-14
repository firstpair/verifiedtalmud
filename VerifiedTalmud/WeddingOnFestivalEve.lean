import VerifiedTalmud.Catalog
/-! 9a:2–3. The answer rests on the main joy lasting a single day. It holds for the view based on joy and for the view based on exertion alike: each is chiefly one day. -/
namespace Talmud.WeddingOnFestivalEve
open Catalog

def paragraph2 : List String := ["לא", "קשיא", "למאן", "דאמר", "משום", "שמחה", "עיקר", "שמחה", "חד", "יומא", "הוא"]
def paragraph3 : List String := ["למ\"ד", "משום", "טירחא", "עיקר", "טירחא", "חד", "יומא", "הוא", "למ\"ד", "משום", "ביטול", "פריה", "ורביה", "לחד", "יומא", "לא", "משהי", "איניש", "נפשיה"]

def words : List String := paragraph2 ++ paragraph3
abbrev eveAllowed (mainJoyOneDay mainToilOneDay : Bool) := mainJoyOneDay && mainToilOneDay

theorem textualCase (week main : Nat) :
    ((words.drop 6).take 5 = ["עיקר", "שמחה", "חד", "יומא", "הוא"]) ∧
    (week = 7 → main = 1 → week - main = 6) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (j t : Bool) :
    ((words.drop 14).take 5 = ["עיקר", "טירחא", "חד", "יומא", "הוא"]) ∧
    (eveAllowed j t = true ↔ j = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases t <;> decide

end Talmud.WeddingOnFestivalEve
