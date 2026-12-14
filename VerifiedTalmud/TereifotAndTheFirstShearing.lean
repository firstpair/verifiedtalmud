import VerifiedTalmud.Catalog
/-! 136b:15–17. The first flag marks a tereifa, the second Rabbi Shimon’s view. Rabbi Shimon exempts tereifot from the first shearing. The first flag marks learning from the tithe of animals by the word flock, the second a tereifa. The tithe excludes a tereifa, so the first shearing does too. -/
namespace Talmud.TereifotAndTheFirstShearing
open Catalog

def paragraph15 : List String := ["אמר", "רבינא", "הא", "מני", "ר'", "שמעון", "היא", "דתניא", "ר'", "שמעון", "פוטר", "את", "הטרפות", "מראשית", "הגז", "מאי", "טעמא", "דר'", "שמעון", "יליף", "נתינה", "נתינה", "ממתנות", "מה", "מתנות", "טרפה", "לא", "אף", "ראשית", "הגז", "נמי", "טרפה", "לא"]
def paragraph16 : List String := ["ואי", "יליף", "נתינה", "נתינה", "ממתנות", "לילף", "נתינה", "נתינה", "מתרומה", "מה", "תרומה", "בארץ", "אין", "בחו\"ל", "לא", "אף", "ראשית", "הגז", "נמי", "בארץ", "אין", "בחו\"ל", "לא", "אלמה", "תנן", "ראשית", "הגז", "נוהג", "בארץ", "ובחוצה", "לארץ"]
def paragraph17 : List String := ["אלא", "היינו", "טעמא", "דר\"ש", "דיליף", "צאן", "צאן", "ממעשר", "מה", "מעשר", "טרפה", "לא", "אף", "ראשית", "הגז", "טרפה", "לא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev owes (tereifa shimonView : Bool) : Bool := !(tereifa && shimonView)
abbrev exempt (fromTithe tereifa : Bool) : Bool := fromTithe && tereifa

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["אמר", "רבינא", "הא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 8).take 3 = ["ר'", "שמעון", "פוטר"]) else
  false

theorem textualCase (t s : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 8).take 7 = ["ר'", "שמעון", "פוטר", "את", "הטרפות", "מראשית", "הגז"]) ∧
    (owes true true = false ∧ owes false s = true ∧ owes t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 68).take 4 = ["דיליף", "צאן", "צאן", "ממעשר"]) ∧
    (exempt true true = true ∧ exempt false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TereifotAndTheFirstShearing
