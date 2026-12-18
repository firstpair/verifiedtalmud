import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 16a:1. Rav Adda bar Ahava reads greatness as a feature of the person. The argument applies that premise to a tribal chief in the case discussed. The numbered namesake remains unresolved. Compare greatness of the accused and greatness of the matter as rival criteria in this argument. -/
namespace Talmud.AChiefAsAGreatPerson
open Catalog

def words : List String := ["בנשיא", "שבט", "שחטא", "עסקינן", "מי", "לא", "אמר", "רב", "אדא", "בר", "אהבה", "(שמות", "יח,", "כב)", "כל", "הדבר", "הגדול", "יביאו", "אליך", "דבריו", "של", "גדול", "האי", "נמי", "גדול", "הוא"]

abbrev forum1263 (greatPerson greatMatter : Bool) (personal : Bool) := if personal then greatPerson else greatMatter

def inPassage (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((words.drop 7).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 0).take 4 = ["בנשיא", "שבט", "שחטא", "עסקינן"] ∧
     (words.drop 14).take 12 = ["כל", "הדבר", "הגדול", "יביאו", "אליך", "דבריו", "של", "גדול", "האי", "נמי", "גדול", "הוא"]) ∧
    (forum1263 true m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (p m : Bool) :
    (inPassage «rav-adda-bar-ahava-unspecified» = true ∧
     (words.drop 19).take 3 = ["דבריו", "של", "גדול"]) ∧
    (forum1263 p m true ≠ forum1263 p m false ↔ p ≠ m) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases m <;> decide

end Talmud.AChiefAsAGreatPerson
