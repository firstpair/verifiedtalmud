import VerifiedTalmud.Catalog
/-! 63b:2. On his reading the ruling teaches something new, which the phrase introduces. The first flag says the reading derives a new point, the second that it is Rav Pappa’s reading. On his reading nothing new follows, so the phrase has nothing to introduce; the difficulty stands. -/
namespace Talmud.ZevidPappaZotOmeret
open Catalog

def words : List String := ["בשלמא", "לרב", "זביד", "היינו", "דקתני", "זאת", "אומרת", "אלא", "לרב", "פפא", "מאי", "זאת", "אומרת", "קשיא:"]

abbrev fitsZotOmeret (derivesNovelty pappaReading : Bool) : Bool := derivesNovelty && !pappaReading

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 3 = ["בשלמא", "לרב", "זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 7).take 3 = ["אלא", "לרב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 0).take 7 = ["בשלמא", "לרב", "זביד", "היינו", "דקתני", "זאת", "אומרת"]) ∧
    (fitsZotOmeret true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 6 = ["אלא", "לרב", "פפא", "מאי", "זאת", "אומרת"]) ∧
    (fitsZotOmeret d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ZevidPappaZotOmeret
