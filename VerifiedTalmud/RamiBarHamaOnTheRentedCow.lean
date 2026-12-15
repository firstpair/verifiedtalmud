import VerifiedTalmud.Catalog
/-! 96b:6–8. The first flag marks Rabbi Yosei’s view, the second a cow first rented from an outside owner. The Rabbis say the borrower pays the renter, so the first owner never receives the cow’s value and there is nothing to ask. The flags are as before. Rabbi Yosei says the cow’s value returns to the original owner, so when the cow was rented from someone else the question of whether the husband is borrower or renter matters. -/
namespace Talmud.RamiBarHamaOnTheRentedCow
open Catalog

def paragraph6 : List String := ["אלא", "כי", "קא", "מיבעיא", "לרמי", "בר", "חמא", "כגון", "דאגרא", "איהי", "פרה", "מעלמא", "והדר", "נסבה"]
def paragraph7 : List String := ["ואליבא", "דרבנן", "דאמרי", "שואל", "משלם", "לשוכר", "לא", "תיבעי", "לך", "דודאי", "שאילה", "בבעלים", "היא"]
def paragraph8 : List String := ["כי", "תיבעי", "לך", "אליבא", "דר'", "יוסי", "דאמר", "תחזיר", "פרה", "לבעלים", "הראשונים", "מאי", "שואל", "הוי", "או", "שוכר", "הוי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev ownerGetsCow (yoseisView rentedOut : Bool) : Bool := yoseisView && rentedOut

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 4).take 3 = ["לרמי", "בר", "חמא"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 14).take 9 = ["ואליבא", "דרבנן", "דאמרי", "שואל", "משלם", "לשוכר", "לא", "תיבעי", "לך"]) ∧
    (ownerGetsCow false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 33).take 5 = ["דאמר", "תחזיר", "פרה", "לבעלים", "הראשונים"]) ∧
    (ownerGetsCow true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RamiBarHamaOnTheRentedCow
