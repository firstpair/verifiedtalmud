import VerifiedTalmud.Catalog
/-! 114a:3. One who eats a fat tail must hide in the attic from his creditors. The first flag is that he ate a costly delicacy; the second that he owns little. One who eats cress may lie down openly by the town dump, since he owes no one. The first flag is that he ate a costly delicacy; the second that he owns little. -/
namespace Talmud.UllaProverbOfTheFatTail
open Catalog

def words : List String := ["כי", "אתא", "עולא", "אמר", "מתלא", "מתלין", "במערבא", "דאכיל", "אליתא", "טשי", "בעליתא", "דאכיל", "קקולי", "אקיקלי", "דמתא", "שכיב:"]

abbrev hides (ateDelicacy : Bool) (ownsLittle : Bool) : Bool := ateDelicacy && ownsLittle

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 2).take 1 = ["עולא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 7).take 4 = ["דאכיל", "אליתא", "טשי", "בעליתא"]) ∧
    (hides true true = true ∧ hides false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (d : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 11).take 4 = ["דאכיל", "קקולי", "אקיקלי", "דמתא"]) ∧
    (hides false true = false ∧ hides d false = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.UllaProverbOfTheFatTail
