import VerifiedTalmud.Catalog
/-! 43a:2–3. ר״א is read as Rabbi Elazar, as the English has it. If he put in his hand first, he is liable for impurity only; if he brought his whole body in at once, impurity and entry come together. The first flag says he entered whole, the second that impurity reached him before full entry. It is impossible that his toes should not enter first, so impurity reaches him before the entry is complete, and only one liability remains. -/
namespace Talmud.ToesBeforeBodyEntry
open Catalog

def paragraph2 : List String := ["אלא", "אמר", "ר\"א", "צירף", "ידו", "משום", "טומאה", "איכא", "משום", "ביאה", "ליכא", "וצירף", "גופו", "טומאה", "וביאה", "בהדי", "הדדי", "קאתו", "הא", "אי", "אפשר", "דלא", "עייל", "חוטמו", "ברישא", "ונחית", "ליה", "טומאה"]
def paragraph3 : List String := ["אלא", "אמר", "רבא", "הכניס", "ידו", "משום", "טומאה", "איכא", "משום", "ביאה", "ליכא", "הכניס", "גופו", "טומאה", "וביאה", "בהדי", "הדדי", "קא", "אתיין", "והא", "אי", "אפשר", "דלא", "עייל", "אצבעתא", "דכרעיה", "ברישא", "ונחת", "להו", "טומאה"]

def words : List String := paragraph2 ++ paragraph3
abbrev lashes (enteredWhole impurityBeforeEntry : Bool) : Nat := if enteredWhole && !impurityBeforeEntry then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 3 = ["אמר", "ר\"א", "צירף"]) else
  if p = «rava» then decide ((words.drop 28).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 3).take 8 = ["צירף", "ידו", "משום", "טומאה", "איכא", "משום", "ביאה", "ליכא"]) ∧
    (lashes false i = 1 ∧ lashes true false = 2) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rava» = true ∧
     (words.drop 47).take 11 = ["והא", "אי", "אפשר", "דלא", "עייל", "אצבעתא", "דכרעיה", "ברישא", "ונחת", "להו", "טומאה"]) ∧
    (lashes true true = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToesBeforeBodyEntry
