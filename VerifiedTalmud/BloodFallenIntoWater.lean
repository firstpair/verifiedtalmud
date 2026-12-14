import VerifiedTalmud.Catalog
/-! 78a:3–4. The flags mark blood falling into water (rather than water into blood) and the commandment to cover blood. Blood falling into water is lost drop by drop; water falling into blood is judged by appearance. For covering the blood it is not so: blood that fell into water must still be covered. -/
namespace Talmud.BloodFallenIntoWater
open Catalog

def paragraph3 : List String := ["גמ׳", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "ל\"ש", "אלא", "שנפלו", "מים", "לתוך", "דם", "אבל", "נפל", "דם", "לתוך", "מים", "ראשון", "ראשון", "בטל"]
def paragraph4 : List String := ["אמר", "רב", "פפא", "ולענין", "כיסוי", "אינו", "כן", "לפי", "שאין", "דחוי", "במצות:"]

def words : List String := paragraph3 ++ paragraph4
abbrev nullified (bloodIntoWater forCovering : Bool) := bloodIntoWater && !forCovering

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוחנן"]) else
  if p = «rav-pappa» then decide ((words.drop 22).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 13).take 8 = ["אבל", "נפל", "דם", "לתוך", "מים", "ראשון", "ראשון", "בטל"]) ∧
    (nullified true false = true ∧ nullified false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 24).take 4 = ["ולענין", "כיסוי", "אינו", "כן"]) ∧
    (nullified b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.BloodFallenIntoWater
