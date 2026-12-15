import VerifiedTalmud.Catalog
/-! 111a:9. Rav Anan: anyone buried in Eretz Yisrael; flags: buried in the land, the altar is of earth. An altar of earth (adama) here and “His land (admato) atones for His people” there; burial outside the land does not share it. -/
namespace Talmud.BuriedInTheLandAsUnderTheAltar
open Catalog

def words : List String := ["אמר", "רב", "ענן", "כל", "הקבור", "בארץ", "ישראל", "כאילו", "קבור", "תחת", "המזבח", "כתיב", "הכא", "(שמות", "כ,", "כד)", "מזבח", "אדמה", "תעשה", "לי", "וכתיב", "התם", "(דברים", "לב,", "מג)", "וכפר", "אדמתו", "עמו"]

abbrev atoned (buriedInLand altarOfEarth : Bool) : Bool := buriedInLand && altarOfEarth

def inPassage (p : Person) : Bool :=
  if p = «rav-anan» then decide ((words.drop 1).take 2 = ["רב", "ענן"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-anan» = true ∧
     (words.drop 3).take 8 = ["כל", "הקבור", "בארץ", "ישראל", "כאילו", "קבור", "תחת", "המזבח"]) ∧
    (atoned a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-anan» = true ∧
     (words.drop 16).take 4 = ["מזבח", "אדמה", "תעשה", "לי"]) ∧
    (atoned true true = true ∧ atoned false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BuriedInTheLandAsUnderTheAltar
