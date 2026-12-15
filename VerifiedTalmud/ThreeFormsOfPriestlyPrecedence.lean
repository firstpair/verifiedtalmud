import VerifiedTalmud.Catalog
/-! 28b:28. The school of Rabbi Yishmael lists opening, blessing and taking a choice portion. The choice portion intervenes between the verb and the position marker. -/
namespace Talmud.ThreeFormsOfPriestlyPrecedence
open Catalog

def words : List String := ["וכהן", "גופיה", "מנלן", "דתנא", "דבי", "ר'", "ישמעאל", "(ויקרא", "כא,", "ח)", "וקדשתו", "לכל", "דבר", "שבקדושה", "לפתוח", "ראשון", "ולברך", "ראשון", "וליטול", "מנה", "יפה", "ראשון"]

abbrev first61 (w : String) := (words.drop (words.idxOf w + 1)).head?

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 6).take 1 = ["ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 14).take 8 = ["לפתוח", "ראשון", "ולברך", "ראשון", "וליטול", "מנה", "יפה", "ראשון"]) ∧
    (words.count "ראשון" = 3 ∧ first61 "לפתוח" = some "ראשון" ∧ first61 "ולברך" = some "ראשון") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 18).take 4 = ["וליטול", "מנה", "יפה", "ראשון"]) ∧
    (first61 "וליטול" = some "מנה" ∧ first61 "מנה" = some "יפה" ∧ first61 "יפה" = some "ראשון") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeFormsOfPriestlyPrecedence
