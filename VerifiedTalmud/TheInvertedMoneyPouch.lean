import VerifiedTalmud.Catalog
/-! 92b:6. For the two orientations of the pouch, the Sages and Rabbi Yehuda diverge exactly when its opening points down. The admitted examples supply opposite outcomes. Only for the downward opening does Rabbi Yehuda’s ruling have the liability of his example while the Sages give the exemption of theirs. -/
namespace Talmud.TheInvertedMoneyPouch
open Catalog

def words : List String := ["ולאחריו", "ובא", "לו", "לאחריו", "תנאי", "היא", "דתניא", "[המוציא", "מעות", "בפונדתו", "ופיה", "למעלה", "חייב", "פיה", "למטה", "רבי", "יהודה", "מחייב", "וחכמים", "פוטרין", "אמר", "להן", "ר'", "יהודה", "אי", "אתם", "מודים", "בלאחריו", "ובא", "לו", "לאחריו", "שהוא", "חייב", "ואמרו", "לו", "ואי", "אתה", "מודה", "כלאחר", "ידו", "ורגלו", "שהוא", "פטור"]

def yehuda (_up : Bool) := true
def sages (up : Bool) := up

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 15).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 10).take 10 = ["ופיה", "למעלה", "חייב", "פיה", "למטה", "רבי", "יהודה", "מחייב", "וחכמים", "פוטרין"]) ∧
    (yehuda u ≠ sages u ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 24).take 9 = ["אי", "אתם", "מודים", "בלאחריו", "ובא", "לו", "לאחריו", "שהוא", "חייב"] ∧
     (words.drop 35).take 8 = ["ואי", "אתה", "מודה", "כלאחר", "ידו", "ורגלו", "שהוא", "פטור"]) ∧
    ((yehuda u = true ∧ sages u = false) ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.TheInvertedMoneyPouch
