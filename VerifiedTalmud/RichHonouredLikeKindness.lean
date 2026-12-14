import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 86a:2. Rabbi Yehuda HaNasi and Rabbi Akiva, on Rava bar Mari’s exposition. The flags mark kindness and truth, which the wealthy are able to sustain. -/
namespace Talmud.RichHonouredLikeKindness
open Catalog

def words : List String := ["רבי", "מכבד", "עשירים", "ר'", "עקיבא", "מכבד", "עשירים", "כדדרש", "רבא", "בר", "מרי", "(תהלים", "סא,", "ח)", "ישב", "עולם", "לפני", "אלהים", "חסד", "ואמת", "מן", "ינצרוהו", "אימתי", "ישב", "עולם", "לפני", "אלהים", "בזמן", "שחסד", "ואמת", "מן", "ינצרוהו"]

abbrev honoursWealthy (p : Person) : Bool := p = «rabi» || p = «rabbi-akiva»
abbrev enthroned (kindness truth : Bool) := kindness && truth

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 3 = ["רבי", "מכבד", "עשירים"]) else
  if p = «rabbi-akiva» then decide ((words.drop 4).take 3 = ["עקיבא", "מכבד", "עשירים"]) else
  if p = «rava-b-mari» then decide ((words.drop 7).take 4 = ["כדדרש", "רבא", "בר", "מרי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rava-b-mari» = true ∧
     (words.drop 0).take 3 = ["רבי", "מכבד", "עשירים"]) ∧
    (honoursWealthy «rabi» = true ∧ honoursWealthy «rabbi-akiva» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (k t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rava-b-mari» = true ∧
     (words.drop 27).take 3 = ["בזמן", "שחסד", "ואמת"]) ∧
    (enthroned k t = true ↔ (k = true ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases t <;> decide

end Talmud.RichHonouredLikeKindness
