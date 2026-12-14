import VerifiedTalmud.Catalog
/-! 146b:6. The flags mark a man who said “write” and an evident assessment of intent. Rabbi Shimon Shezuri’s case had “write”, which the mishna’s case lacks. An evident assessment of intent decides that case, and it is absent here. -/
namespace Talmud.WriteADeedOrEvidentIntent
open Catalog

def words : List String := ["ורב", "נחמן", "מאי", "טעמא", "לא", "מוקים", "לה", "כרבי", "שמעון", "שזורי", "שאני", "התם", "דאמר", "כתבו", "ורב", "ששת", "מ\"ט", "לא", "מוקים", "לה", "כרבי", "שמעון", "בן", "מנסיא", "אומדנא", "דמוכח", "שאני"]

abbrev giftStands (saidWrite evidentIntent : Bool) := saidWrite || evidentIntent

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 0).take 3 = ["ורב", "נחמן", "מאי"]) else
  if p = «rav-sheshet» then decide ((words.drop 14).take 2 = ["ורב", "ששת"]) else
  if p = «rabbi-shimon-shezuri» then decide ((words.drop 7).take 3 = ["כרבי", "שמעון", "שזורי"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((words.drop 20).take 4 = ["כרבי", "שמעון", "בן", "מנסיא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 10).take 4 = ["שאני", "התם", "דאמר", "כתבו"]) ∧
    (giftStands true e = true ∧ giftStands false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-shimon-shezuri» = true ∧
     inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 24).take 3 = ["אומדנא", "דמוכח", "שאני"]) ∧
    (giftStands w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WriteADeedOrEvidentIntent
