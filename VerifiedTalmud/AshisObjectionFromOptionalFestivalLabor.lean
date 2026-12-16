import VerifiedTalmud.Catalog
/-! 68b:14. Rav Ashi argues even on Rabbi Eliezer’s optional festival premise. Model the comparison by requiring permission for the accompanying act on Shabbat to imply permission on the festival. Both flags concern the associated rabbinic restriction. The permitted categories of principal labor motivate the direction of the comparison. -/
namespace Talmud.AshisObjectionFromOptionalFestivalLabor
open Catalog

def words : List String := ["אמר", "רב", "אשי", "ולמאי", "דקאמר", "ר'", "אליעזר", "נמי", "י\"ט", "רשות", "אית", "ליה", "פירכא", "ומה", "י\"ט", "שהתיר", "בו", "מלאכה", "של", "רשות", "לא", "התיר", "שבות", "שעמה", "שבת", "שלא", "התיר", "בה", "אלא", "מלאכה", "של", "מצוה", "אינו", "דין", "שלא", "תתיר", "שבות", "שעמה"]

abbrev monotone109 (shabbat festival : Bool) := !shabbat || festival

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["רב", "אשי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 5).take 2 = ["ר'", "אליעזר"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 0).take 7 = ["אמר", "רב", "אשי", "ולמאי", "דקאמר", "ר'", "אליעזר"] ∧
     (words.drop 20).take 4 = ["לא", "התיר", "שבות", "שעמה"] ∧
     (words.drop 32).take 6 = ["אינו", "דין", "שלא", "תתיר", "שבות", "שעמה"]) ∧
    (monotone109 s false = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s f : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 3 = ["מלאכה", "של", "רשות"] ∧
     (words.drop 29).take 3 = ["מלאכה", "של", "מצוה"] ∧
     (words.drop 32).take 6 = ["אינו", "דין", "שלא", "תתיר", "שבות", "שעמה"]) ∧
    (monotone109 s f = false ↔ s = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases f <;> decide

end Talmud.AshisObjectionFromOptionalFestivalLabor
