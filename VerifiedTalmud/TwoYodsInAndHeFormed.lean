import VerifiedTalmud.Catalog
/-! 18a:20–21. The first flag marks the view that Adam was made with two faces, which reads the two yods as two formations; the second marks the reading of Rabbi Shimon ben Pazi. For the view that Eve was made from a tail, Rabbi Shimon ben Pazi reads the two yods as two woes: from my inclination and from my Creator. Without either reading the two yods are unexplained. -/
namespace Talmud.TwoYodsInAndHeFormed
open Catalog

def paragraph20 : List String := ["בשלמא", "למ\"ד", "פרצוף", "היינו", "דכתיב", "(בראשית", "ב,", "ז)", "וייצר", "תרין", "יודין", "אלא", "למ\"ד", "זנב", "מאי", "וייצר"]
def paragraph21 : List String := ["כדר\"ש", "בן", "פזי", "דא\"ר", "שמעון", "בן", "פזי", "אוי", "לי", "מיצרי", "אוי", "לי", "מיוצרי"]

def words : List String := paragraph20 ++ paragraph21
abbrev explainsTwoYods (twoFacesView woeView : Bool) := twoFacesView || woeView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-pazzi» then decide ((words.drop 20).take 3 = ["שמעון", "בן", "פזי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 8).take 3 = ["וייצר", "תרין", "יודין"]) ∧
    (explainsTwoYods true w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence  :
    (inPassage «rabbi-shimon-b-pazzi» = true ∧
     (words.drop 23).take 6 = ["אוי", "לי", "מיצרי", "אוי", "לי", "מיוצרי"]) ∧
    (explainsTwoYods false true = true ∧ explainsTwoYods false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoYodsInAndHeFormed
