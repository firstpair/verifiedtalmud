import VerifiedTalmud.Catalog
/-! 24a:10–13. Order the roles as reading, translating, introductory Shema prayers, leading the service and priestly blessing. Record personal eligibility before substitution. Hold present blindness fixed. Compare the general permission to Yehuda’s stated restriction. -/
namespace Talmud.ReadingTranslatingAndLeading
open Catalog

def paragraph10 : List String := ["מתני׳", "המפטיר", "בנביא", "הוא", "פורס", "על", "שמע", "והוא", "עובר", "לפני", "התיבה", "והוא", "נושא", "את", "כפיו", "ואם", "היה", "קטן", "אביו", "או", "רבו", "עוברין", "על", "ידו"]
def paragraph11 : List String := ["קטן", "קורא", "בתורה", "ומתרגם", "אבל", "אינו", "פורס", "על", "שמע", "ואינו", "עובר", "לפני", "התיבה", "ואינו", "נושא", "את", "כפיו"]
def paragraph12 : List String := ["פוחח", "פורס", "את", "שמע", "ומתרגם", "אבל", "אינו", "קורא", "בתורה", "ואינו", "עובר", "לפני", "התיבה", "ואינו", "נושא", "את", "כפיו"]
def paragraph13 : List String := ["סומא", "פורס", "את", "שמע", "ומתרגם", "רבי", "יהודה", "אומר", "כל", "שלא", "ראה", "מאורות", "מימיו", "אינו", "פורס", "על", "שמע:"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev roles (minor : Bool) := (minor,true,!minor,false,false)
abbrev leadsShema (yehuda everSaw : Bool) := !yehuda || everSaw

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 63).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 15).take 9 = ["ואם", "היה", "קטן", "אביו", "או", "רבו", "עוברין", "על", "ידו"] ∧
     (words.drop 24).take 4 = ["קטן", "קורא", "בתורה", "ומתרגם"] ∧
     (words.drop 41).take 5 = ["פוחח", "פורס", "את", "שמע", "ומתרגם"]) ∧
    (roles true = (true,true,false,false,false) ∧ roles false = (false,true,true,false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 58).take 17 = ["סומא", "פורס", "את", "שמע", "ומתרגם", "רבי", "יהודה", "אומר", "כל", "שלא", "ראה", "מאורות", "מימיו", "אינו", "פורס", "על", "שמע:"]) ∧
    (leadsShema true e ≠ leadsShema false e ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ReadingTranslatingAndLeading
