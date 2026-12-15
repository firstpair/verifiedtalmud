import VerifiedTalmud.Catalog
/-! 29a:5–7. Asked by Rav Pappa, Rava says it teaches a case that is threefold: in blood, flesh and sacrificial portions. The flags mark each of the three. Rav Ashi stated it before Rav Mattana, who explained the detail-and-general argument; anyone the model marks as hearing it is Rav Mattana. -/
namespace Talmud.ThirdDayInTheHolinessPortion
open Catalog

def paragraph5 : List String := ["אמר", "ליה", "רב", "פפא", "לרבא", "לדידך", "שלישי", "דפרשת", "קדושים", "תהיו", "מאי", "דרשת", "ביה", "ההוא", "מיבעי", "ליה", "למקום", "שיהא", "משולש", "בדם", "בבשר", "ובאימורין"]
def paragraph6 : List String := ["תיפוק", "לי", "מקרא", "קמא", "אם", "האכל", "יאכל", "מדאפקיה", "רחמנא", "בלשון", "שלישי"]
def paragraph7 : List String := ["אמר", "רב", "אשי", "אמריתה", "לשמעתא", "קמיה", "דרב", "מתנה", "א\"ל", "אי", "מהתם", "הוה", "אמינא", "שלישי", "פרט", "פיגול", "כלל", "ונעשה", "כלל", "מוסף", "על", "הפרט", "ואיתרבו", "שאר", "מקומות", "קא", "משמע", "לן"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev threefold (blood flesh portions : Bool) : Bool := blood && flesh && portions
abbrev heard (p : Person) : Bool := decide (p = «rav-matenah»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 4 = ["אמר", "ליה", "רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 4).take 1 = ["לרבא"]) else
  if p = «rav-ashi» then decide ((words.drop 33).take 3 = ["אמר", "רב", "אשי"]) else
  if p = «rav-matenah» then decide ((words.drop 39).take 2 = ["דרב", "מתנה"]) else
  false

theorem textualCase (f g : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 18).take 4 = ["משולש", "בדם", "בבשר", "ובאימורין"]) ∧
    (threefold true true true = true ∧ threefold false f g = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases g <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-matenah» = true ∧
     (words.drop 36).take 5 = ["אמריתה", "לשמעתא", "קמיה", "דרב", "מתנה"]) ∧
    (∀ p : Person, heard p = true → p = «rav-matenah») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

end Talmud.ThirdDayInTheHolinessPortion
