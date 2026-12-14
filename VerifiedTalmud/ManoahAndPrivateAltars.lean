import VerifiedTalmud.Catalog
/-! 119b:5–6. The first flag marks the reading that both words mean Shiloh, the second the Shiloh period. On that reading private altars were forbidden, so Manoah’s offering was a provisional ruling. It follows Rabbi Shimon ben Yoḥai that both words mean Jerusalem, so private altars were permitted while the Tabernacle stood at Shiloh. -/
namespace Talmud.ManoahAndPrivateAltars
open Catalog

def paragraph5 : List String := ["אלא", "למ\"ד", "זו", "וזו", "שילה", "ובמות", "הוה", "אסירן", "מאי", "ויקח", "מנוח", "הוראת", "שעה", "היתה"]
def paragraph6 : List String := ["תנא", "דבי", "רבי", "ישמעאל", "כרבי", "שמעון", "בן", "יוחי", "דאמר", "זו", "וזו", "ירושלים", "וסימניך", "משכי", "גברא", "לגברי:"]

def words : List String := paragraph5 ++ paragraph6
abbrev privateAltarAllowed (bothShiloh shilohPeriod : Bool) : Bool := !(bothShiloh && shilohPeriod)

def inPassage (p : Person) : Bool :=
  if p = «manoah» then decide ((words.drop 10).take 1 = ["מנוח"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 16).take 2 = ["רבי", "ישמעאל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 18).take 4 = ["כרבי", "שמעון", "בן", "יוחי"]) else
  false

theorem textualCase  :
    (inPassage «manoah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 5).take 9 = ["ובמות", "הוה", "אסירן", "מאי", "ויקח", "מנוח", "הוראת", "שעה", "היתה"]) ∧
    (privateAltarAllowed true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «manoah» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 18).take 8 = ["כרבי", "שמעון", "בן", "יוחי", "דאמר", "זו", "וזו", "ירושלים"]) ∧
    (privateAltarAllowed false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ManoahAndPrivateAltars
