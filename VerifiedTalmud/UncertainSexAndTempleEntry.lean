import VerifiedTalmud.Catalog
/-! 28b:2–3. No, although the impurity is certain and teruma they touch is burned; the first flag is a definite sex, the second certain impurity. “Both male and female” covers only a definite male or female; Ulla assigns the baraita to Rabbi Eliezer (taken as Rabbi Eliezer ben Hyrcanus). -/
namespace Talmud.UncertainSexAndTempleEntry
open Catalog

def paragraph2 : List String := ["לימא", "מסייע", "ליה", "טומטום", "ואנדרוגינוס", "שראו", "לובן", "או", "אודם", "אין", "חייבין", "על", "ביאת", "מקדש", "ואין", "שורפין", "עליהם", "את", "התרומה", "ראו", "לובן", "ואודם", "כאחת", "אין", "חייבין", "על", "ביאת", "מקדש", "אבל", "שורפין", "עליהם", "את", "התרומה"]
def paragraph3 : List String := ["מ\"ט", "לאו", "משום", "שנאמר", "(במדבר", "ה,", "ג)", "מזכר", "ועד", "נקבה", "תשלחו", "זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס", "אמר", "עולא", "לא", "הא", "מני", "ר'", "אליעזר", "היא"]

def words : List String := paragraph2 ++ paragraph3
abbrev templeLiable (definiteSex certainImpure : Bool) : Bool := definiteSex && certainImpure

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 51).take 3 = ["אמר", "עולא", "לא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 57).take 2 = ["אליעזר", "היא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 19).take 9 = ["ראו", "לובן", "ואודם", "כאחת", "אין", "חייבין", "על", "ביאת", "מקדש"]) ∧
    (templeLiable false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 44).take 7 = ["זכר", "ודאי", "נקבה", "ודאית", "ולא", "טומטום", "ואנדרוגינוס"]) ∧
    (templeLiable true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UncertainSexAndTempleEntry
