import VerifiedTalmud.Catalog
/-! 25a:4. The flag says the body is covered; Rav Ḥisda forbids recital otherwise. The first flag says the verse speaks of all the bones, the second that they speak in praise; all the bones must take part, as the verse says. -/
namespace Talmud.AllMyBonesShallSay
open Catalog

def words : List String := ["ורב", "חסדא", "אמר", "אסור", "לקרות", "ק\"ש", "מ\"ט", "דרב", "חסדא", "דכתיב", "(תהלים", "לה,", "י)", "כל", "עצמותי", "תאמרנה", "ה'", "מי", "כמוך:"]

abbrev mayRecite (p : Person) (bodyCovered : Bool) : Bool := if p = «rav-chisda» then bodyCovered else true
abbrev bonesPraise (bones speak : Bool) : Bool := bones && speak

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["ורב", "חסדא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 5 = ["ורב", "חסדא", "אמר", "אסור", "לקרות"]) ∧
    (mayRecite «rav-chisda» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 13).take 3 = ["כל", "עצמותי", "תאמרנה"]) ∧
    (bonesPraise a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AllMyBonesShallSay
