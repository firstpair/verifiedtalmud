import VerifiedTalmud.Catalog
/-! 16a:8. The first flag says the Satan is also the evil inclination, the second that he is also the angel of death. Reish Lakish affirms both, so the one being has three aspects. ר״ל here is the name Reish Lakish. “Only spare his life” shows that Job’s life depended on him, which adds the third aspect. -/
namespace Talmud.SatanInclinationAndAngelOfDeath
open Catalog

def words : List String := ["אמר", "ר\"ל", "הוא", "שטן", "הוא", "יצר", "הרע", "הוא", "מלאך", "המות", "הוא", "שטן", "דכתיב", "(איוב", "ב,", "ז)", "ויצא", "השטן", "מאת", "פני", "ה'", "הוא", "יצר", "הרע", "כתיב", "התם", "(בראשית", "ו,", "ה)", "רק", "רע", "כל", "היום", "וכתיב", "הכא", "(רק", "את", "נפשו", "שמור)", "[(איוב", "א,", "יב)", "רק", "אליו", "אל", "תשלח", "ידך]", "הוא", "מלאך", "המות", "דכתיב", "(איוב", "ב,", "ו)", "(רק)", "[אך]", "את", "נפשו", "שמור", "אלמא", "בדידיה", "קיימא"]

abbrev aspects (inclination angel : Bool) : Nat := 1 + (if inclination then 1 else 0) + (if angel then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem textualCase (i a : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 8 = ["הוא", "שטן", "הוא", "יצר", "הרע", "הוא", "מלאך", "המות"]) ∧
    (aspects true true = 3 ∧ aspects i a ≤ 3) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases a <;> decide

theorem consequence (i : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 59).take 3 = ["אלמא", "בדידיה", "קיימא"]) ∧
    (aspects i true = aspects i false + 1) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.SatanInclinationAndAngelOfDeath
