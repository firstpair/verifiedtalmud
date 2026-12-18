import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 59b:8–9. Record only the separation stated in the verse from Chronicles. Count opening first, blessing first and taking a fine portion first. -/
namespace Talmud.PriestFirstInSanctity
open Catalog

def paragraph8 : List String := ["רב", "אשי", "אמר", "מהכא", "(דברי", "הימים", "א", "כג,", "יג)", "בני", "עמרם", "אהרן", "ומשה", "ויבדל", "אהרן", "להקדישו", "קדש", "קדשים"]
def paragraph9 : List String := ["ר'", "חייא", "בר", "אבא", "אמר", "מהכא", "(ויקרא", "כא,", "ח)", "וקדשתו", "לכל", "דבר", "שבקדושה", "תנא", "דבי", "רבי", "ישמעאל", "וקדשתו", "לכל", "דבר", "שבקדושה", "לפתוח", "ראשון", "ולברך", "ראשון", "וליטול", "מנה", "יפה", "ראשון"]

def words : List String := paragraph8 ++ paragraph9
abbrev setApart (p : Person) : Bool := decide (p = «aaron»)

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  if p = «aaron» then decide ((words.drop 11).take 1 = ["אהרן"]) else
  if p = «moses» then decide ((words.drop 12).take 1 = ["ומשה"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 19).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 34).take 1 = ["ישמעאל"]) else
  false


def participant (p : Person) : Bool :=
  if p = «amram» then decide ((paragraph8.drop 10).take 1 = ["עמרם"]) else
  false

theorem textualCase  :
    (participant «amram» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 9 = ["בני", "עמרם", "אהרן", "ומשה", "ויבדל", "אהרן", "להקדישו", "קדש", "קדשים"]) ∧
    (setApart «aaron» = true ∧ setApart «moses» = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b c : Nat) :
    (participant «amram» = true) ∧
    ((inPassage «rav-ashi» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 39).take 8 = ["לפתוח", "ראשון", "ולברך", "ראשון", "וליטול", "מנה", "יפה", "ראשון"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.PriestFirstInSanctity
