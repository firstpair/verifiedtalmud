import VerifiedTalmud.Catalog
/-! 37b:5–7. The first flag marks a man whose name is renowned, the second the rule of the baraita. Its author, Rabbi Eliezer ben Ya’akov, is left unnamed because the catalog has two of that name. Their names are known, so their children are known to be theirs. -/
namespace Talmud.RenownedSagesMarryingAway
open Catalog

def paragraph5 : List String := ["יתר", "על", "כן", "אמר", "ר'", "אליעזר", "בן", "יעקב", "לא", "ישא", "אדם", "אשה", "במדינה", "זו", "וילך", "וישא", "אשה", "במדינה", "אחרת", "שמא", "יזדווגו", "זה", "לזה", "ונמצא", "אח", "נושא", "את", "אחותו"]
def paragraph6 : List String := ["איני", "והא", "רב", "כי", "איקלע", "לדרדשיר", "[מכריז]", "ואמר", "מאן", "הויא", "ליומא", "ורב", "נחמן", "כי", "איקלע", "לשכנציב", "[מכריז]", "ואמר", "מאן", "הויא", "ליומא"]
def paragraph7 : List String := ["שאני", "רבנן", "דפקיע", "שמייהו"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev forbiddenAbroad (renowned followsRule : Bool) := followsRule && !renowned

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 29).take 3 = ["והא", "רב", "כי"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 39).take 3 = ["ורב", "נחמן", "כי"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 19).take 4 = ["שמא", "יזדווגו", "זה", "לזה"]) ∧
    (forbiddenAbroad false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 49).take 4 = ["שאני", "רבנן", "דפקיע", "שמייהו"]) ∧
    (forbiddenAbroad true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RenownedSagesMarryingAway
