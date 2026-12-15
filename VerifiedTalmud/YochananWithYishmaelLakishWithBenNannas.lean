import VerifiedTalmud.Catalog
/-! 102a:9–10. Rabbi Yoḥanan with Rabbi Yishmael, who holds that a written “I owe you” binds, and Reish Lakish with ben Nannas, who holds it does not. The first flag is a written “I owe you”; the second that Rabbi Yishmael’s view is followed. According to ben Nannas everyone agrees that “I owe you” does not bind; the dispute lies elsewhere. The first flag is a written “I owe you”; the second that Rabbi Yishmael’s view is followed. -/
namespace Talmud.YochananWithYishmaelLakishWithBenNannas
open Catalog

def paragraph9 : List String := ["לימא", "רבי", "יוחנן", "דאמר", "כרבי", "ישמעאל", "וריש", "לקיש", "דאמר", "כבן", "ננס"]
def paragraph10 : List String := ["אליבא", "דבן", "ננס", "כ\"ע", "לא", "פליגי"]

def words : List String := paragraph9 ++ paragraph10
abbrev bound (iOweYou : Bool) (yishmael : Bool) : Bool := iOweYou && yishmael

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 4).take 2 = ["כרבי", "ישמעאל"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["וריש", "לקיש"]) else
  if p = «rabbi-shimon-b-nannas» then decide ((words.drop 9).take 2 = ["כבן", "ננס"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 0).take 11 = ["לימא", "רבי", "יוחנן", "דאמר", "כרבי", "ישמעאל", "וריש", "לקיש", "דאמר", "כבן", "ננס"]) ∧
    (bound true true = true ∧ bound w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-shimon-b-nannas» = true ∧
     (words.drop 11).take 6 = ["אליבא", "דבן", "ננס", "כ\"ע", "לא", "פליגי"]) ∧
    (bound w false = false ∧ bound false y = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases y <;> decide

end Talmud.YochananWithYishmaelLakishWithBenNannas
