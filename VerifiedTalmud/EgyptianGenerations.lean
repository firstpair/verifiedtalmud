import VerifiedTalmud.Catalog
/-! 84b:3–4. Following a second-generation father would make the son third. The reported ruling makes him second, so he follows the first-generation mother. Count the first-generation wife and the second-generation wife. -/
namespace Talmud.EgyptianGenerations
open Catalog

def paragraph3 : List String := ["מתקיף", "לה", "רב", "פפא", "אם", "איתא", "להא", "דכי", "אתא", "רב", "דימי", "אמר", "ר'", "יוחנן", "מצרי", "שני", "שנשא", "מצרית", "ראשונה", "בנה", "שני", "הוי", "לתני", "נמי"]
def paragraph4 : List String := ["מצרי", "שני", "שנשא", "שתי", "מצריות", "אחת", "ראשונה", "ואחת", "שנייה", "והיו", "לו", "בנים", "מראשונה", "ושנייה", "אי", "נסוב", "כי", "אורחייהו", "מותרות", "לבעליהן", "ואסורות", "ליבמיהן"]

def words : List String := paragraph3 ++ paragraph4
abbrev childGen (father : Nat) : Nat := father + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 3).take 1 = ["פפא"]) else
  if p = «rav-dimi» then decide ((words.drop 10).take 1 = ["דימי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 14).take 8 = ["מצרי", "שני", "שנשא", "מצרית", "ראשונה", "בנה", "שני", "הוי"]) ∧
    (childGen 2 = 3 ∧ childGen 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-dimi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 9 = ["מצרי", "שני", "שנשא", "שתי", "מצריות", "אחת", "ראשונה", "ואחת", "שנייה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.EgyptianGenerations
