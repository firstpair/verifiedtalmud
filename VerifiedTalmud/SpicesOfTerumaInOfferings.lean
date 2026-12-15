import VerifiedTalmud.Catalog
/-! 76a:1–2. Spices are 0 non-sacred, 1 teruma; the flag marks Rabbi Yishmael’s view. He lets them add even teruma spices; without his view only non-sacred ones are certain. The first flag marks Rabbi Shimon’s view, the second that the purchase limits who may eat it. The first tanna forbids it for that reason; Rabbi Shimon permits. -/
namespace Talmud.SpicesOfTerumaInOfferings
open Catalog

def paragraph1 : List String := ["וכולן", "רשאין", "כהנים", "לשנות", "באכילתן", "לאכלן", "צלויין", "שלוקין", "ומבושלין", "ולתת", "לתוכן", "תבלי", "חולין", "ותבלי", "תרומה", "דברי", "ר'", "ישמעאל", "אמר", "ליה", "הנח", "לתרומת", "תבלין", "דרבנן"]
def paragraph2 : List String := ["איתיביה", "אין", "לוקחין", "תרומה", "בכסף", "מעשר", "מפני", "שממעט", "באכילתה", "ור'", "שמעון", "מתיר", "אישתיק", "ליה"]

def words : List String := paragraph1 ++ paragraph2
abbrev mayAddSpice (kind : Nat) (yishmaelView : Bool) : Bool := kind == 0 || yishmaelView
abbrev mayBuyTeruma (shimonView reducesEating : Bool) : Bool := shimonView || !reducesEating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 15).take 3 = ["דברי", "ר'", "ישמעאל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 3 = ["ור'", "שמעון", "מתיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 9).take 6 = ["ולתת", "לתוכן", "תבלי", "חולין", "ותבלי", "תרומה"]) ∧
    (mayAddSpice 1 true = true ∧ mayAddSpice 0 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 25).take 8 = ["אין", "לוקחין", "תרומה", "בכסף", "מעשר", "מפני", "שממעט", "באכילתה"]) ∧
    (mayBuyTeruma false true = false ∧ mayBuyTeruma true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpicesOfTerumaInOfferings
