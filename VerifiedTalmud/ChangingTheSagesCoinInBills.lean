import VerifiedTalmud.Catalog
/-! 80a:13. The first flag marks a change in the formula, the second Rabbi Meir’s view. For Rabbi Meir the child of the second marriage is a mamzer. Rav Hamnuna, who reports it in the name of Ulla, is left unnamed (catalog distinguishes Rav Hamnuna I and II). On his view any departure from the formula has this effect; an unchanged formula never does. -/
namespace Talmud.ChangingTheSagesCoinInBills
open Catalog

def words : List String := ["אין", "ר\"מ", "לטעמיה", "דא\"ר", "המנונא", "משמיה", "דעולא", "אומר", "היה", "ר\"מ", "כל", "המשנה", "ממטבע", "שטבעו", "חכמים", "בגיטין", "הולד", "ממזר:"]

abbrev childIsMamzer (changedFormula meirView : Bool) := changedFormula && meirView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 3 = ["אומר", "היה", "ר\"מ"]) else
  if p = «ulla» then decide ((words.drop 5).take 2 = ["משמיה", "דעולא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 10).take 7 = ["כל", "המשנה", "ממטבע", "שטבעו", "חכמים", "בגיטין", "הולד"]) ∧
    (childIsMamzer true true = true ∧ childIsMamzer true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 0).take 3 = ["אין", "ר\"מ", "לטעמיה"]) ∧
    (childIsMamzer false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ChangingTheSagesCoinInBills
