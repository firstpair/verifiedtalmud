import VerifiedTalmud.Catalog
/-! 15b:1–2. Increasing water. Dry bread with salt. -/
namespace Talmud.DryBreadInFamine
open Catalog

def paragraph1 : List String := ["הרואה", "אומר", "לאפושי", "מיא", "הוא", "דקא", "עביד"]
def paragraph2 : List String := ["ת\"ש", "דא\"ר", "אלעזר", "בר", "צדוק", "כשהייתי", "לומד", "תורה", "אצל", "ר'", "יוחנן", "החורני", "ראיתי", "שהיה", "אוכל", "פת", "חריבה", "במלח", "בשני", "בצורת", "באתי", "והודעתי", "את", "אבא", "אמר", "לי", "הולך", "לו", "זיתים", "והולכתי", "לו", "ראה", "אותן", "שהן", "לחין", "אמר", "לי", "אין", "אני", "אוכל", "זיתים"]

def words : List String := paragraph1 ++ paragraph2
abbrev olives4769 : Bool := false

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-hachorani» then decide ((words.drop 16).take 3 = ["ר'", "יוחנן", "החורני"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-hachorani» = true ∧
     (words.drop 0).take 7 = ["הרואה", "אומר", "לאפושי", "מיא", "הוא", "דקא", "עביד"]) ∧
    (olives4769 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-hachorani» = true ∧
     (words.drop 19).take 6 = ["ראיתי", "שהיה", "אוכל", "פת", "חריבה", "במלח"]) ∧
    (olives4769 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DryBreadInFamine
