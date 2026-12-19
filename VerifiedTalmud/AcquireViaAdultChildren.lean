import VerifiedTalmud.Catalog
/-! 79b:10–11. The flag says whether adult. Hand like his. -/
namespace Talmud.AcquireViaAdultChildren
open Catalog

def paragraph10 : List String := ["מתני׳", "כיצד", "משתתפין", "במבוי", "מניח", "את", "החבית", "ואומר", "הרי", "זו", "לכל", "בני", "מבוי", "ומזכה", "להן", "על", "ידי", "בנו", "ובתו", "הגדולים", "וע\"י", "עבדו", "ושפחתו", "העברים", "וע\"י", "אשתו"]
def paragraph11 : List String := ["אבל", "אינו", "מזכה", "לא", "ע\"י", "בנו", "ובתו", "הקטנים", "ולא", "ע\"י", "עבדו", "ושפחתו", "הכנענים", "מפני", "שידן", "כידו:"]

def words : List String := paragraph10 ++ paragraph11
abbrev acquires5073 (adult : Bool) : Bool := adult

theorem textualCase  :
    ((words.drop 13).take 7 = ["ומזכה", "להן", "על", "ידי", "בנו", "ובתו", "הגדולים"]) ∧
    (acquires5073 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 39).take 3 = ["מפני", "שידן", "כידו:"]) ∧
    (acquires5073 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AcquireViaAdultChildren
