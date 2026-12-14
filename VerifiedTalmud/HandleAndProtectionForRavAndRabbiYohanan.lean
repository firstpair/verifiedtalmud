import VerifiedTalmud.Catalog
/-! 119a:4–5. The flags mark reading the bone as a handle, siding with the first Tanna, and Rav’s view. For Rav a handle reading follows Ben Nekosa, and a protection reading follows the first Tanna. Ben Nekosa is identified with Rabbi Yehuda ben Nekosa; the word “Rabbi Yehuda” stands in parentheses in the text. Rabbi Yoḥanan reads the whole baraita as a handle and follows the first Tanna. -/
namespace Talmud.HandleAndProtectionForRavAndRabbiYohanan
open Catalog

def paragraph4 : List String := ["איבעית", "אימא", "ביד", "והוא", "דאמר", "(כרבי", "יהודה)", "בן", "נקוסא", "ואיבעית", "אימא", "בשומר", "והוא", "דאמר", "כתנא", "קמא"]
def paragraph5 : List String := ["ור'", "יוחנן", "אמר", "כולה", "ביד", "והוא", "דאמר", "כת\"ק"]

def words : List String := paragraph4 ++ paragraph5
abbrev consistent (asHandle withFirstTanna ravView : Bool) := if ravView then asHandle != withFirstTanna else asHandle && withFirstTanna

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehuda-b-nekosa» then decide ((words.drop 7).take 2 = ["בן", "נקוסא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 17).take 3 = ["יוחנן", "אמר", "כולה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 5 = ["בן", "נקוסא", "ואיבעית", "אימא", "בשומר"]) ∧
    (consistent true false true = true ∧ consistent false true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehuda-b-nekosa» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 17).take 4 = ["יוחנן", "אמר", "כולה", "ביד"]) ∧
    (consistent true true false = true ∧ consistent false t false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.HandleAndProtectionForRavAndRabbiYohanan
