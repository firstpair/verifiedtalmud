import VerifiedTalmud.Catalog
/-! 147b:5–6. The first flag marks a gift of the house or palm itself. Rava reports the ruling from Rav Naḥman. A transfer works for a dying man only if it would work for a healthy one. -/
namespace Talmud.DwellingGrantOfTheDying
open Catalog

def paragraph5 : List String := ["אמר", "רבא", "אמר", "רב", "נחמן", "שכיב", "מרע", "שאמר", "ידור", "פלוני", "בבית", "זה", "יאכל", "פלוני", "פירות", "דקל", "זה", "לא", "אמר", "כלום", "עד", "שיאמר", "תנו", "בית", "זה", "לפלוני", "וידור", "בו", "תנו", "דקל", "זה", "לפלוני", "ויאכל", "פירותיו"]
def paragraph6 : List String := ["למימרא", "דסבר", "ר\"נ", "מילתא", "דאיתא", "בבריא", "איתא", "בשכיב", "מרע", "דליתא", "בבריא", "ליתא", "בשכיב", "מרע", "והא", "אמר", "רבא", "אמר", "רב", "נחמן"]

def words : List String := paragraph5 ++ paragraph6
abbrev works (givesItem healthyCould : Bool) := givesItem && healthyCould

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 4).take 1 = ["נחמן"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 17).take 11 = ["לא", "אמר", "כלום", "עד", "שיאמר", "תנו", "בית", "זה", "לפלוני", "וידור", "בו"]) ∧
    (works false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 37).take 11 = ["מילתא", "דאיתא", "בבריא", "איתא", "בשכיב", "מרע", "דליתא", "בבריא", "ליתא", "בשכיב", "מרע"]) ∧
    (works true h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.DwellingGrantOfTheDying
