import VerifiedTalmud.Catalog
/-! 90a:9–10. The first flag marks ownership of the slave himself, the second ownership of his produce. “His money” is a slave exclusively his, so a master who sold the produce rights does not qualify. Rabbi Eliezer of the baraita is taken to be Rabbi Eliezer ben Hyrcanus. The first flag marks a sale of usufruct property, the second Rabbi Eliezer’s view. Ameimar says such a sale is void, in accordance with Rabbi Eliezer. -/
namespace Talmud.UsufructSalesVoidForRabbiEliezer
open Catalog

def paragraph9 : List String := ["אמר", "רבא", "מ\"ט", "דרבי", "אליעזר", "אמר", "קרא", "(שמות", "כא,", "כא)", "כי", "כספו", "הוא", "כספו", "המיוחד", "לו"]
def paragraph10 : List String := ["כמאן", "אזלא", "הא", "דאמר", "אמימר", "איש", "ואשה", "שמכרו", "בנכסי", "מלוג", "לא", "עשו", "ולא", "כלום", "כמאן", "כרבי", "אליעזר"]

def words : List String := paragraph9 ++ paragraph10
abbrev exclusivelyHis (ownsBody ownsFruits : Bool) : Bool := ownsBody && ownsFruits
abbrev saleValid (usufructSold eliezerView : Bool) : Bool := !(usufructSold && eliezerView)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["אמר", "רבא", "מ\"ט"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 4 = ["דרבי", "אליעזר", "אמר", "קרא"]) else
  if p = «amemar» then decide ((words.drop 19).take 3 = ["דאמר", "אמימר", "איש"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 10).take 6 = ["כי", "כספו", "הוא", "כספו", "המיוחד", "לו"]) ∧
    (exclusivelyHis true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «amemar» = true ∧
     (words.drop 21).take 9 = ["איש", "ואשה", "שמכרו", "בנכסי", "מלוג", "לא", "עשו", "ולא", "כלום"]) ∧
    (saleValid true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.UsufructSalesVoidForRabbiEliezer
