import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 16b:17-18. Rabbi Abbahu narrows return by debtor history while Rava invokes foreclosure and authorization records.
MODEL: Compare the two proposed qualifications of court documents, without assuming a debtor who once denied a debt cannot repay.
-/
namespace Talmud.CourtDocumentRecovery
open Catalog

def test (v : Person) (d f a : Prop) := v=«rabbi-abahu» ∧ d ∨ v=«rava» ∧ (f ∨ a)

def attribution17 : List String := ["איתיביה", "רבי", "ירמיה", "לר'", "אבהו", "כל", "מעשה", "ב\"ד", "הרי", "זה", "יחזיר", "א\"ל", "ירמיה", "ברי", "לא", "כל", "מעשה", "ב\"ד", "שוים", "אלא", "כגון", "שהוחזק", "כפרן"]
def attribution18 : List String := ["אמר", "רבא", "ומשום", "דהוחזק", "כפרן", "חדא", "זמנא", "תו", "לא", "פרע", "כלל", "אלא", "אמר", "רבא", "מתניתין", "בשטר", "חלטאתא", "ואדרכתא", "וכדרבי", "זירא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((attribution17.drop 1).take 2 = ["רבי", "ירמיה"]) else
  if p = «rav-zera» then decide ((attribution18.drop 18).take 2 = ["וכדרבי", "זירא"]) else
  false

theorem criterion (d f a : Prop) :
    (participant «rabbi-yirmeyah» = true ∧
     participant «rav-zera» = true) ∧
    (test «rabbi-abahu» d f a ∧ ¬test «rava» d f a ↔ d ∧ ¬f ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-abahu»,«rava»] at * <;> grind

theorem boundary (d f a : Prop) (h : test «rava» d f a) :
    (participant «rabbi-yirmeyah» = true ∧
     participant «rav-zera» = true) ∧
    (test «rava» (¬d) f a ∧ ¬(test «rabbi-abahu» d f a ↔ test «rabbi-abahu» (¬d) f a)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-abahu»,«rava»] at * <;> grind

end Talmud.CourtDocumentRecovery
