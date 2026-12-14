import VerifiedTalmud.Catalog
/-! 67a:11–13. The first flag says the gentile owner smoothed the pile, the second that we speak of rabbinic law. His smoothing does not exempt the produce from teruma and tithes. That obligation is only rabbinic, a decree on account of wealthy owners who would register their produce to gentiles; by Torah law the gentile’s smoothing exempts it. -/
namespace Talmud.GentilesSmoothingAndTheRabbinicDecree
open Catalog

def paragraph11 : List String := ["ועוד", "איתיביה", "רבינא", "לרבא", "חלת", "עובד", "כוכבים", "בארץ", "ותרומתו", "בחוצה", "לארץ", "מודיעין", "אותו", "שהוא", "פטור", "חלתו", "נאכלת", "לזרים", "ותרומתו", "אינה", "מדמעת", "הא", "תרומתו", "בארץ", "אסורה", "ומדמעת"]
def paragraph12 : List String := ["והא", "האי", "תנא", "דאמר", "מירוח", "העובד", "כוכבים", "אינו", "פוטר", "גלגול", "העובד", "כוכבים", "פוטר"]
def paragraph13 : List String := ["מדרבנן", "גזירה", "משום", "בעלי", "כיסים"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev obligated (gentileSmoothed rabbinicLaw : Bool) : Bool := !gentileSmoothed || rabbinicLaw

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 1).take 2 = ["איתיביה", "רבינא"]) else
  if p = «rava» then decide ((words.drop 3).take 2 = ["לרבא", "חלת"]) else
  false

theorem textualCase (x : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 5 = ["מירוח", "העובד", "כוכבים", "אינו", "פוטר"]) ∧
    (obligated true true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

theorem consequence (r : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «rava» = true ∧
     (words.drop 39).take 5 = ["מדרבנן", "גזירה", "משום", "בעלי", "כיסים"]) ∧
    (obligated true false = false ∧ obligated false r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.GentilesSmoothingAndTheRabbinicDecree
