import VerifiedTalmud.Catalog
/-! 115a:10–12. Let g, s and d be the times of the theft, the sale and the owner’s despair on one scale. A true flag marks despair that came before the change of possession. The other view makes no such distinction. -/
namespace Talmud.DespairAfterTransfer
open Catalog

def paragraph10 : List String := ["רב", "זביד", "אמר", "כגון", "שנתייאשו", "הבעלים", "ביד", "לוקח", "ולא", "נתייאשו", "ביד", "גנב"]
def paragraph11 : List String := ["ובהא", "פליגי", "מר", "סבר", "יאוש", "ואח\"כ", "שינוי", "רשות", "קני", "שינוי", "רשות", "ואח\"כ", "יאוש", "לא", "קני", "ומ\"ס", "לא", "שנא"]
def paragraph12 : List String := ["רב", "פפא", "אמר", "בגלימא", "דכ\"ע", "לא", "פליגי", "דהדר", "למריה", "והכא", "בעשו", "בו", "תקנת", "השוק", "קמיפלגי"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev acquires (despairFirst : Bool) := despairFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 1).take 1 = ["זביד"]) else
  if p = «rav-pappa» then decide ((words.drop 31).take 1 = ["פפא"]) else
  false

theorem textualCase (g s d : Nat) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 8 = ["שנתייאשו", "הבעלים", "ביד", "לוקח", "ולא", "נתייאשו", "ביד", "גנב"]) ∧
    (g < s → s < d → g < d ∧ ¬ d < s) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rav-zevid» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 18).take 3 = ["שינוי", "רשות", "קני"]) ∧
    (acquires d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DespairAfterTransfer
