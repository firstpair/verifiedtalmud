import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 82a:3–4. The flags mark a Torah scholar, a priest, and the forbidden relations. A scholar will have no son among the scholars, a priest no son who presents an offering. One who has relations with a Gentile woman is as if he married into idolatry: “and has married the daughter of a foreign god”. The flags mark a Gentile woman and the relations. -/
namespace Talmud.MarryingTheDaughterOfAForeignGod
open Catalog

def paragraph3 : List String := ["וכתיב", "בתריה", "(מלאכי", "ב,", "יב)", "יכרת", "ה'", "לאיש", "אשר", "יעשנה", "ער", "ועונה", "(מאלהי)", "יעקב", "ומגיש", "מנחה", "לה'", "צבאות", "אם", "ת\"ח", "הוא", "לא", "יהיה", "לו", "ער", "בחכמים", "ועונה", "בתלמידים", "אם", "כהן", "הוא", "לא", "יהיה", "לו", "בן", "מגיש", "מנחה", "לה'", "צבאות"]
def paragraph4 : List String := ["א\"ר", "חייא", "בר", "אבויה", "כל", "הבא", "על", "הכותית", "כאילו", "מתחתן", "בעבודת", "כוכבים", "דכתיב", "ובעל", "בת", "אל", "נכר", "וכי", "בת", "יש", "לו", "לאל", "נכר", "אלא", "זה", "הבא", "על", "הכותית"]

def words : List String := paragraph3 ++ paragraph4
abbrev cutOff (scholar priest relations : Bool) : Bool := relations && (scholar || priest)
abbrev marriesIdol (gentileWoman relation : Bool) : Bool := gentileWoman && relation

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hiyya-b-avuya» then decide ((words.drop 40).take 3 = ["חייא", "בר", "אבויה"]) else
  false

theorem textualCase (s p : Bool) :
    (inPassage «rabbi-hiyya-b-avuya» = true ∧
     (words.drop 28).take 9 = ["אם", "כהן", "הוא", "לא", "יהיה", "לו", "בן", "מגיש", "מנחה"]) ∧
    (cutOff s true true = true ∧ cutOff s p false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-hiyya-b-avuya» = true ∧
     (words.drop 43).take 8 = ["כל", "הבא", "על", "הכותית", "כאילו", "מתחתן", "בעבודת", "כוכבים"]) ∧
    (marriesIdol true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MarryingTheDaughterOfAForeignGod
