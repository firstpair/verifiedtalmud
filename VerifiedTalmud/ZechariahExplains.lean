import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21a:13. A true value marks the one who explained it. Each is said to have stated the matter without explaining it. -/
namespace Talmud.ZechariahExplains
open Catalog

def words : List String := ["אמר", "רב", "חסדא", "דריש", "מרי", "בר", "מר", "מאי", "דכתיב", "(תהלים", "קיט,", "צו)", "לכל", "תכלה", "ראיתי", "קץ", "רחבה", "מצותך", "מאד", "דבר", "זה", "אמרו", "דוד", "ולא", "פירשו", "אמרו", "איוב", "ולא", "פירשו", "אמרו", "יחזקאל", "ולא", "פירשו", "עד", "שבא", "זכריה", "בן", "עדו", "ופירשו"]

abbrev explained (p : Person) : Bool := decide (p = «zechariah»)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 2).take 1 = ["חסדא"]) else
  if p = «king-david» then decide ((words.drop 22).take 1 = ["דוד"]) else
  if p = «job-of-uz» then decide ((words.drop 26).take 1 = ["איוב"]) else
  if p = «ezekiel» then decide ((words.drop 30).take 1 = ["יחזקאל"]) else
  if p = «zechariah» then decide ((words.drop 35).take 3 = ["זכריה", "בן", "עדו"]) else
  false


def participant (p : Person) : Bool :=
  if p = «marei-b-mar» then decide ((words.drop 4).take 3 = ["מרי", "בר", "מר"]) else
  if p = «iddo» then decide ((words.drop 37).take 1 = ["עדו"]) else
  false

theorem textualCase  :
    (participant «marei-b-mar» = true ∧
     participant «iddo» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «king-david» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «zechariah» = true ∧
     (words.drop 33).take 6 = ["עד", "שבא", "זכריה", "בן", "עדו", "ופירשו"]) ∧
    (explained «zechariah» = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «marei-b-mar» = true ∧
     participant «iddo» = true) ∧
    ((inPassage «rav-chisda» = true ∧
     inPassage «king-david» = true ∧
     inPassage «job-of-uz» = true ∧
     inPassage «ezekiel» = true ∧
     inPassage «zechariah» = true ∧
     (words.drop 21).take 12 = ["אמרו", "דוד", "ולא", "פירשו", "אמרו", "איוב", "ולא", "פירשו", "אמרו", "יחזקאל", "ולא", "פירשו"]) ∧
    (explained «king-david» = false ∧ explained «job-of-uz» = false ∧ explained «ezekiel» = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZechariahExplains
