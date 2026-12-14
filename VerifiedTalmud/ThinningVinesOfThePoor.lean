import VerifiedTalmud.Catalog
/-! 4b:1–3. The first flag marks his own vines and the second Rabbi Meir’s view. Rabbi Yehuda permits both. The flags mark ditches at the roots of olive trees and at the roots of vines. -/
namespace Talmud.ThinningVinesOfThePoor
open Catalog

def paragraph1 : List String := ["מדלין", "שלופי", "כדתנן", "המידל", "בגפנים", "כשם", "שהוא", "מידל", "בשלו", "כך", "הוא", "מידל", "בשל", "עניים", "דברי", "ר'", "יהודה", "רבי", "מאיר", "אומר", "בשלו", "רשאי", "ואינו", "רשאי", "בשל", "עניים"]
def paragraph2 : List String := ["אמר", "ליה", "והתניא", "מדלין", "מים", "לירקות", "כדי", "לאוכלן", "אמר", "ליה", "אי", "תניא", "תניא:"]
def paragraph3 : List String := ["ואין", "עושין", "עוגיות", "לגפנים:", "מאי", "עוגיות", "אמר", "רב", "יהודה", "בנכי", "תניא", "נמי", "הכי", "אלו", "הן", "עוגיות", "בדידין", "שבעיקרי", "זיתים", "ושבעיקרי", "גפנים"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev mayThin (ownVines meirView : Bool) := ownVines || !meirView
abbrev isDitch (atOliveRoots atVineRoots : Bool) := atOliveRoots || atVineRoots

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 16).take 3 = ["יהודה", "רבי", "מאיר"]) else
  if p = «rabbi-meir» then decide ((words.drop 17).take 4 = ["רבי", "מאיר", "אומר", "בשלו"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 45).take 4 = ["אמר", "רב", "יהודה", "בנכי"]) else
  false

theorem textualCase (o m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 20).take 6 = ["בשלו", "רשאי", "ואינו", "רשאי", "בשל", "עניים"]) ∧
    (mayThin o m = false ↔ (o = false ∧ m = true)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases m <;> decide

theorem consequence (o v : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 55).take 5 = ["בדידין", "שבעיקרי", "זיתים", "ושבעיקרי", "גפנים"]) ∧
    (isDitch o v = false ↔ (o = false ∧ v = false)) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases v <;> decide

end Talmud.ThinningVinesOfThePoor
