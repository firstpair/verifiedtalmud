import VerifiedTalmud.Catalog
/-! 7b:9–10. First flag: the name alludes to David’s songs and praises; second: David, who sated God with songs, descended from her. The derivation of 7b:10 is attributed to an unspecified Rabbi Eliezer. The same flags: a name and its outcome correspond, as the verse is read “who has made names in the earth”. -/
namespace Talmud.TheNameRuth
open Catalog

def paragraph9 : List String := ["רות", "מאי", "רות", "א\"ר", "יוחנן", "שזכתה", "ויצא", "ממנה", "דוד", "שריוהו", "להקב\"ה", "בשירות", "ותשבחות"]
def paragraph10 : List String := ["מנא", "לן", "דשמא", "גרים", "אמר", "רבי", "אליעזר", "דאמר", "קרא", "(תהלים", "מו,", "ט)", "לכו", "חזו", "מפעלות", "ה'", "אשר", "שם", "שמות", "בארץ", "אל", "תקרי", "שמות", "אלא", "שמות:"]

def words : List String := paragraph9 ++ paragraph10
abbrev nameFits (meaning destiny : Bool) : Bool := meaning == destiny

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 1 = ["יוחנן"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 4 = ["שזכתה", "ויצא", "ממנה", "דוד"]) ∧
    (nameFits true true = true ∧ nameFits true false = false ∧ nameFits m m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 4 = ["אל", "תקרי", "שמות", "אלא"]) ∧
    (nameFits m m = true ∧ nameFits false true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TheNameRuth
