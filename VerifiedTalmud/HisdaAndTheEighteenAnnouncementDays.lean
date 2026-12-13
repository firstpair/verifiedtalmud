import VerifiedTalmud.Catalog
/-! 22a:4–5. Take the reported eighteen announcement days over sixty days as given. Replacing one consecutive schedule by one extended schedule adds thirty elapsed days but removes twelve announcements. In a sequence of nonoverlapping full schedules, the elapsed time and number of announcements together determine how many times each schedule was used. No particular calendar alignment is assumed. -/
namespace Talmud.HisdaAndTheEighteenAnnouncementDays
open Catalog

def paragraph4 : List String := ["אמר", "ליה", "הכי", "אמר", "רב", "חסדא", "מאבימי", "קולפי", "טאבי", "בלעי", "עלה", "דהא", "שמעתא", "בא", "להכריז", "רצופים", "שלשים"]
def paragraph5 : List String := ["בשני", "ובחמישי", "ששים", "ואע\"ג", "דכי", "חשיב", "להו", "מר", "ליומי", "הכרזה", "לא", "הוו", "אלא", "תמניסר", "יומי", "כיון", "דמשכא", "מילתא", "שמעי", "אינשי"]

def words : List String := paragraph4 ++ paragraph5
def count (x y : Nat) := 30*x+18*y
def elapsed (x y : Nat) := 30*x+60*y

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 4).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (x y : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 15).take 2 = ["רצופים", "שלשים"] ∧
     (words.drop 17).take 3 = ["בשני", "ובחמישי", "ששים"] ∧
     (words.drop 27).take 5 = ["לא", "הוו", "אלא", "תמניסר", "יומי"]) ∧
    (elapsed x (y+1) = elapsed (x+1) y + 30 ∧ count x (y+1)+12 = count (x+1) y) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed count
  omega

theorem consequence (x y a b : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 30).take 2 = ["תמניסר", "יומי"] ∧
     (words.drop 32).take 5 = ["כיון", "דמשכא", "מילתא", "שמעי", "אינשי"]) ∧
    (elapsed x y = elapsed a b → count x y = count a b → x = a ∧ y = b) := by
  refine ⟨by decide, ?_⟩
  unfold elapsed count
  omega

end Talmud.HisdaAndTheEighteenAnnouncementDays
