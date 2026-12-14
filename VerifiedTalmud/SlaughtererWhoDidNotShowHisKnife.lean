import VerifiedTalmud.Catalog
/-! 18a:3–4. The first flag marks a knife later found good, the second that he showed it to a sage. On Rava’s ruling, as the next paragraph limits it, the meat is forbidden when the knife was not shown and is not found good. Where the knife is found good, Rav Huna’s ban applies and the meat is not forbidden; Ravina adds that bad meat is spoiled so it is not sold even to a gentile. -/
namespace Talmud.SlaughtererWhoDidNotShowHisKnife
open Catalog

def paragraph3 : List String := ["אמר", "רב", "הונא", "האי", "טבחא", "דלא", "סר", "סכינא", "קמי", "חכם", "משמתינן", "ליה", "ורבא", "אמר", "מעברינן", "ליה", "ומכרזינן", "אבשריה", "דטרפה", "היא"]
def paragraph4 : List String := ["ולא", "פליגי", "כאן", "בשנמצאת", "סכינו", "יפה", "כאן", "בשלא", "נמצאת", "סכינו", "יפה", "רבינא", "אמר", "היכא", "דלא", "נמצאת", "סכינו", "יפה", "ממסמס", "ליה", "בפרתא", "דאפי'", "לעובד", "כוכבים", "נמי", "לא", "מזדבן"]

def words : List String := paragraph3 ++ paragraph4
abbrev meatForbidden (knifeFoundGood shown : Bool) : Bool := !shown && !knifeFoundGood

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rava» then decide ((words.drop 12).take 1 = ["ורבא"]) else
  if p = «ravina-(i)» then decide ((words.drop 31).take 1 = ["רבינא"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 16).take 4 = ["ומכרזינן", "אבשריה", "דטרפה", "היא"]) ∧
    (meatForbidden false false = true ∧ meatForbidden g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     inPassage «rava» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 22).take 4 = ["כאן", "בשנמצאת", "סכינו", "יפה"]) ∧
    (meatForbidden true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SlaughtererWhoDidNotShowHisKnife
