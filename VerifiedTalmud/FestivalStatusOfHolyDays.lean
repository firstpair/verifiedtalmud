import VerifiedTalmud.Catalog
/-! 19a:9. A true flag denotes Atzeret and a false flag Rosh Hashana or Yom Kippur. Being like a festival concerns the effect on mourning. The Sages treat Atzeret like the festivals and the other two days like Shabbat. -/
namespace Talmud.FestivalStatusOfHolyDays
open Catalog

def words : List String := ["רבן", "גמליאל", "אומר", "ראש", "השנה", "ויום", "הכפורים", "כרגלים", "וחכמים", "אומרים", "לא", "כדברי", "זה", "ולא", "כדברי", "זה", "אלא", "עצרת", "כרגלים", "ראש", "השנה", "ויוה\"כ", "כשבת:"]

abbrev gamliel (_atzeret : Bool) := true
abbrev sages (atzeret : Bool) := atzeret

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 1 = ["גמליאל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 0).take 8 = ["רבן", "גמליאל", "אומר", "ראש", "השנה", "ויום", "הכפורים", "כרגלים"]) ∧
    (gamliel d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 16).take 5 = ["אלא", "עצרת", "כרגלים", "ראש", "השנה"]) ∧
    (gamliel d ≠ sages d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.FestivalStatusOfHolyDays
