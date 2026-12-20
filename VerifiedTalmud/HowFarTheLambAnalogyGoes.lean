import VerifiedTalmud.Catalog
/-! 49b:7, 49b:8, 49b:9. Restrict Mar Zutra’s example to redemption, with the local life and species restrictions learned from the paschal lamb. A criterion specific to redemption leaves Rabbi Yitzḥak Nappaḥa’s separate reading about the bull logically open. For an otherwise eligible animal compare importing all three paschal specifications with dropping them. Each missing specification separates the tests. Keep species and the exclusion of slaughtered or mortally injured animals as two summary conditions. Dropping both would also admit every rejected category. -/
namespace Talmud.HowFarTheLambAnalogyGoes
open Catalog

def paragraph7 : List String := ["מתיב", "מר", "זוטרא", "אין", "פודין", "לא", "בעגל", "ולא", "בחיה", "ולא", "בשחוטה", "ולא", "בטריפה", "ולא", "בכלאים", "ולא", "בכוי", "אלא", "בשה", "שאני", "התם", "דיליף", "שה", "שה", "מפסח"]
def paragraph8 : List String := ["אי", "מה", "להלן", "זכר", "תם", "ובן", "שנה", "אף", "כאן", "זכר", "תם", "ובן", "שנה", "ת\"ל", "(שמות", "יג,", "יג)", "תפדה", "תפדה", "ריבה"]
def paragraph9 : List String := ["אי", "תפדה", "תפדה", "ריבה", "אפילו", "כולהו", "נמי", "אם", "כן", "שה", "מאי", "אהני", "ליה"]
def context49bp5 : List String := ["איתיביה", "רבי", "אמי", "לרבי", "יצחק", "נפחא", "נמנין", "ומושכין", "ידיהן", "ממנו", "עד", "שישחט", "ואם", "איתא", "עד", "שיזרוק", "מיבעי", "ליה"]
def context49bp4 : List String := ["רבי", "חנינא", "אומר", "בפר", "ולא", "בדמו", "של", "פר", "וריש", "לקיש", "אמר", "בפר", "ואפילו", "בדמו", "של", "פר", "רבי", "אמי", "אמר", "בפר", "ולא", "בדמו", "של", "פר", "רבי", "יצחק", "אמר", "בפר", "ואפילו", "בדמו", "של", "פר"]
def words : List String := paragraph7 ++ paragraph8 ++ paragraph9

def eligible (kind intactLife : Bool) := kind && intactLife
def bullReading (alive blood countsBlood : Bool) := alive || (blood && countsBlood)
def strict (kind intactLife male whole year : Bool) :=
  eligible kind intactLife && male && whole && year

def inPassage (p : Person) : Bool :=
  if p = «mar-zutra» then decide ((words.drop 1).take 2 = ["מר", "זוטרא"]) else
  if p = «rabbi-yitzhak-nappaha» then decide ((context49bp5.drop 3).take 3 = ["לרבי", "יצחק", "נפחא"]) else
  false

theorem liveAnimal (b : Bool) :
    (inPassage «mar-zutra» = true ∧
     inPassage «rabbi-yitzhak-nappaha» = true ∧
     (context49bp4.drop 12).take 4 = ["ואפילו", "בדמו", "של", "פר"] ∧
     (words.drop 9).take 4 = ["ולא", "בשחוטה", "ולא", "בטריפה"] ∧
     (words.drop 21).take 4 = ["דיליף", "שה", "שה", "מפסח"]) ∧
    (eligible true false = false ∧ (bullReading false b true ≠ bullReading false b false ↔ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem limitsOnBorrowing (m w y : Bool) :
    (inPassage «mar-zutra» = true ∧
     (words.drop 28).take 4 = ["זכר", "תם", "ובן", "שנה"] ∧
     (words.drop 42).take 3 = ["תפדה", "תפדה", "ריבה"]) ∧
    (strict true true m w y ≠ eligible true true ↔ m = false ∨ w = false ∨ y = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases w <;> cases y <;> decide

theorem remainingBoundary (k l : Bool) :
    ((words.drop 52).take 6 = ["אם", "כן", "שה", "מאי", "אהני", "ליה"]) ∧
    (eligible k l ≠ true ↔ k = false ∨ l = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases l <;> decide

end Talmud.HowFarTheLambAnalogyGoes
