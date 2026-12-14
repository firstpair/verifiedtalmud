import VerifiedTalmud.Catalog
/-! 128b:20–22. If he cut it and then designated it as food it is pure; if he designated it and then cut it, it is impure. The flags mark the designation and a cut that follows it. Rabbi Asi, who missed the study hall, asked Rabbi Zeira and raised the case of designation before cutting; the function maps him to the Sage he asked. -/
namespace Talmud.IntentionBeforeSevering
open Catalog

def paragraph20 : List String := ["ת\"ר", "החותך", "כזית", "בשר", "מאבר", "מן", "החי", "חתכו", "ואח\"כ", "חישב", "עליו", "טהור"]
def paragraph21 : List String := ["חישב", "עליו", "ואח\"כ", "חתכו", "טמא"]
def paragraph22 : List String := ["רבי", "אסי", "לא", "על", "לבי", "מדרשא", "אשכחיה", "לרבי", "זירא", "א\"ל", "מאי", "אמור", "בבי", "מדרשא", "א\"ל", "מאי", "קשיא", "לך", "אמר", "ליה", "דקתני", "חישב", "ואח\"כ", "חתכו", "טמא"]

def words : List String := paragraph20 ++ paragraph21 ++ paragraph22
abbrev fleshImpure (intended cutAfterIntent : Bool) : Bool := intended && cutAfterIntent
abbrev askedOf (p : Person) : Person := if p = «rabbi-assi» then «rav-zera» else p

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 17).take 2 = ["רבי", "אסי"]) else
  if p = «rav-zera» then decide ((words.drop 24).take 2 = ["לרבי", "זירא"]) else
  false

theorem textualCase (i c : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 4).take 4 = ["מאבר", "מן", "החי", "חתכו"]) ∧
    (fleshImpure true false = false ∧ (fleshImpure i c = true ↔ i = true ∧ c = true)) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 32).take 3 = ["מאי", "קשיא", "לך"]) ∧
    (askedOf «rabbi-assi» = «rav-zera» ∧ fleshImpure true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IntentionBeforeSevering
