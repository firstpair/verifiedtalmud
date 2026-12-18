import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 43a:8–9. Compare the plain judicial reading with the proposed heavenly-only reading. The latter leaves the sender exempt in court. Within these alternatives both readings affirm some liability, even though only one assigns it to a human court. -/
namespace Talmud.ShammaiSenderLiability
open Catalog

def paragraph8 : List String := ["והא", "דתני", "האומר", "לשלוחו", "צא", "הרוג", "את", "הנפש", "הוא", "חייב", "ושולחיו", "פטור", "שמאי", "הזקן", "אומר", "משום", "חגי", "הנביא", "שולחיו", "חייב", "שנא'", "(שמואל", "ב", "יב,", "ט)", "אותו", "הרגת", "בחרב", "בני", "עמון"]
def paragraph9 : List String := ["מאי", "טעמיה", "דשמאי", "הזקן", "קסבר", "שני", "כתובים", "הבאים", "כאחד", "מלמדין", "והוא", "ההוא", "לא", "דריש", "ואיבעית", "אימא", "לעולם", "דריש", "ומאי", "חייב", "חייב", "בדיני", "שמים"]

def words : List String := paragraph8 ++ paragraph9
abbrev senderCourt (literalReading : Bool) := literalReading
abbrev senderHeavenOnly (literalReading : Bool) := !literalReading

def inPassage (p : Person) : Bool :=
  if p = «shammai» then decide ((words.drop 12).take 1 = ["שמאי"]) else
  if p = «haggai» then decide ((words.drop 16).take 1 = ["חגי"]) else
  false

def attribution12 : List String := ["ואידך", "הרי", "לך", "כחרב", "בני", "עמון", "מה", "חרב", "בני", "עמון", "אין", "אתה", "נענש", "עליו", "אף", "אוריה", "החתי", "אי", "אתה", "נענש", "עליו", "מאי", "טעמא", "מורד", "במלכות", "הוה", "דקאמר", "ליה", "(שמואל", "ב", "יא,", "יא)", "ואדוני", "יואב", "וכל", "עבדי", "אדוני", "על", "פני", "השדה", "חונים"]

def participant (p : Person) : Bool :=
  if p = «king-david» then decide ((paragraph8.drop 26).take 1 = ["הרגת"]) else
  if p = «uriah-the-hittite» then decide ((attribution12.drop 15).take 2 = ["אוריה", "החתי"]) else
  if p = «yoav» then decide ((attribution12.drop 33).take 1 = ["יואב"]) else
  false

theorem textualCase (r : Bool) :
    (participant «king-david» = true ∧
     participant «uriah-the-hittite» = true ∧
     participant «yoav» = true) ∧
    ((inPassage «shammai» = true ∧
     inPassage «haggai» = true ∧
     (words.drop 12).take 8 = ["שמאי", "הזקן", "אומר", "משום", "חגי", "הנביא", "שולחיו", "חייב"] ∧
     (words.drop 48).take 5 = ["ומאי", "חייב", "חייב", "בדיני", "שמים"]) ∧
    (senderCourt r = false ↔ senderHeavenOnly r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (participant «king-david» = true ∧
     participant «uriah-the-hittite» = true ∧
     participant «yoav» = true) ∧
    ((inPassage «shammai» = true ∧
     inPassage «haggai» = true ∧
     (words.drop 18).take 2 = ["שולחיו", "חייב"] ∧
     (words.drop 50).take 3 = ["חייב", "בדיני", "שמים"]) ∧
    ((senderCourt r || senderHeavenOnly r) = true ∧ senderCourt r ≠ senderHeavenOnly r)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ShammaiSenderLiability
