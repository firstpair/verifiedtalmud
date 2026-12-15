import VerifiedTalmud.Catalog
/-! 92a:4–5. The first flag marks one witness to the husband’s death, the second two witnesses who later say he is alive. In the whole Torah one witness is not believed, yet here he is, so it is a ruling. Once two witnesses forbid her, another single witness does not permit her again, which shows the first permission was an error, not a ruling. -/
namespace Talmud.OneWitnessPermitsTwoForbid
open Catalog

def paragraph4 : List String := ["א\"ר", "נחמן", "תדע", "דהוראה", "היא", "דבכל", "התורה", "כולה", "עד", "אחד", "לא", "מהימן", "והכא", "מהימן", "מ\"ט", "לאו", "משום", "דהוראה", "היא", "אמר", "רבא", "תדע", "דטעות", "הוא", "דאילו", "הורו", "ב'ד", "בחלב", "ובדם", "להיתירא", "והדר", "חזו", "טעמא", "לאיסורא", "כי", "הדרי", "ואמרי", "להיתירא", "לא", "משגחינן", "להו"]
def paragraph5 : List String := ["ואילו", "היכא", "דאתא", "עד", "אחד", "שרינא", "אתו", "תרי", "אסרנא", "כי", "הדר", "אתא", "עד", "אחרינא", "שרינן", "לה", "מ\"ט", "לאו", "משום", "דטעות", "הוא"]

def words : List String := paragraph4 ++ paragraph5
abbrev permittedToMarry (oneWitness twoAgainst : Bool) : Bool := oneWitness && !twoAgainst

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 2 = ["א\"ר", "נחמן"]) else
  if p = «rava» then decide ((words.drop 20).take 1 = ["רבא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 8).take 6 = ["עד", "אחד", "לא", "מהימן", "והכא", "מהימן"]) ∧
    (permittedToMarry w false = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rava» = true ∧
     (words.drop 41).take 9 = ["ואילו", "היכא", "דאתא", "עד", "אחד", "שרינא", "אתו", "תרי", "אסרנא"]) ∧
    (permittedToMarry w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.OneWitnessPermitsTwoForbid
