import VerifiedTalmud.Catalog
/-! 55a:2–3. Married off by her father, her marriage is by Torah law and she leaves only with a bill of divorce. She eats teruma, although her marriage is only rabbinic; the flags mark marriage to a priest and minority. -/
namespace Talmud.DeafMuteMarriedByHerFather
open Catalog

def paragraph2 : List String := ["מתני׳", "העיד", "רבי", "יוחנן", "בן", "גודגדא", "על", "החרשת", "שהשיאה", "אביה", "שהיא", "יוצאה", "בגט"]
def paragraph3 : List String := ["ועל", "קטנה", "בת", "ישראל", "שנשאת", "לכהן", "שאוכלת", "בתרומה", "ואם", "מתה", "בעלה", "יורשה"]

def words : List String := paragraph2 ++ paragraph3
abbrev needsDivorce (deafMute marriedByFather : Bool) : Bool := !deafMute || marriedByFather
abbrev eatsTeruma (marriedToPriest minor : Bool) : Bool := marriedToPriest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-gudgada» then decide ((words.drop 3).take 3 = ["יוחנן", "בן", "גודגדא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 8).take 5 = ["שהשיאה", "אביה", "שהיא", "יוצאה", "בגט"]) ∧
    (needsDivorce true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yohanan-b-gudgada» = true ∧
     (words.drop 19).take 2 = ["שאוכלת", "בתרומה"]) ∧
    (eatsTeruma true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.DeafMuteMarriedByHerFather
