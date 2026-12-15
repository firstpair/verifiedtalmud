import VerifiedTalmud.Catalog
/-! 9a:4. Blessing until your lips wear out from saying “enough”; the flags mark tithing and saying enough. Had he reached that verse he would not have needed his teachers; the teacher Hoshaya named there is left unnamed, since the catalog’s Rabbi Oshaya and Rav Hoshaya cannot be told apart here. -/
namespace Talmud.UntilYourLipsWearOut
open Catalog

def words : List String := ["מאי", "עד", "בלי", "די", "אמר", "רמי", "בר", "חמא", "אמר", "רב", "עד", "שיבלו", "שפתותיכם", "מלומר", "די", "א\"ל", "אי", "הות", "מטי", "התם", "להאי", "פסוקא", "לא", "הוית", "צריכנא", "לך", "ולהושעיא", "רבך"]

abbrev blessed (tithes saysEnough : Bool) : Bool := tithes && !saysEnough
abbrev needsTeacher (reachedVerse asked : Bool) : Bool := !reachedVerse && asked

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 4).take 4 = ["אמר", "רמי", "בר", "חמא"]) else
  if p = «rav» then decide ((words.drop 8).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 5 = ["עד", "שיבלו", "שפתותיכם", "מלומר", "די"]) ∧
    (blessed true false = true ∧ blessed false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rami-b-hama» = true ∧
     inPassage «rav» = true ∧
     (words.drop 16).take 6 = ["אי", "הות", "מטי", "התם", "להאי", "פסוקא"]) ∧
    (needsTeacher true a = false ∧ needsTeacher false a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.UntilYourLipsWearOut
