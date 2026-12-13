import VerifiedTalmud.Catalog
/-! 23a:2. Rabbah gives creation of fragrance as the reason in the earthenware case. With a fragrant result fixed, the prior absence of that fragrance is decisive for this reason. Rabbah and Rav Yosef use the same reason for silk. Once an application has produced a scent, another application while that scent remains cannot count as a second creation under the same test. -/
namespace Talmud.RabbahAndYosefOnScentedSilk
open Catalog

def words : List String := ["ורבה", "אמר", "על", "גבי", "חרס", "נמי", "אסור", "משום", "דקא", "מוליד", "ריחא", "רבה", "ורב", "יוסף", "דאמרי", "תרוייהו", "סחופי", "כסא", "אשיראי", "ביומא", "טבא", "אסור", "מ\"ט", "משום", "דקמוליד", "ריחא"]

def novel (already after : Bool) := !already && after

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 11).take 1 = ["רבה"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 12).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase (beforeScent : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 2).take 9 = ["על", "גבי", "חרס", "נמי", "אסור", "משום", "דקא", "מוליד", "ריחא"]) ∧
    (novel beforeScent true = true ↔ beforeScent = false) := by
  refine ⟨by decide, ?_⟩
  cases beforeScent <;> decide

theorem consequence (a b c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 16).take 6 = ["סחופי", "כסא", "אשיראי", "ביומא", "טבא", "אסור"] ∧
     (words.drop 23).take 3 = ["משום", "דקמוליד", "ריחא"]) ∧
    (novel a b = true → novel b c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> decide

end Talmud.RabbahAndYosefOnScentedSilk
