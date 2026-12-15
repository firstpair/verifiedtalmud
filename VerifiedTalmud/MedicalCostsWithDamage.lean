import VerifiedTalmud.Catalog
/-! 85b:2–3. The first flag marks a case where compensation for damage is paid, the second the doubled verb “verappo yerappe”. The doubling teaches that medical costs are paid even where damage is paid. That a doctor is permitted to heal. The Gemara answers that the doubled form yields both lessons, so one lesson is added to the plain one. -/
namespace Talmud.MedicalCostsWithDamage
open Catalog

def paragraph2 : List String := ["רב", "פפא", "משמיה", "דרבא", "אמר", "אמר", "קרא", "ורפא", "ירפא", "ליתן", "רפואה", "במקום", "נזק"]
def paragraph3 : List String := ["האי", "מבעי", "ליה", "לכדתנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "ורפא", "ירפא", "מכאן", "שניתנה", "רשות", "לרופא", "לרפאות", "א\"כ", "נכתוב", "קרא", "ורופא", "ירפא", "ש\"מ", "ליתן", "רפואה", "במקום", "נזק"]

def words : List String := paragraph2 ++ paragraph3
abbrev medicalDue (paysDamage verseDoubled : Bool) : Bool := verseDoubled || !paysDamage
abbrev lessons (doubled : Bool) (base : Nat) : Nat := if doubled then base + 1 else base

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rava» then decide ((words.drop 2).take 2 = ["משמיה", "דרבא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 17).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 4 = ["ליתן", "רפואה", "במקום", "נזק"]) ∧
    (medicalDue d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rava» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 4 = ["שניתנה", "רשות", "לרופא", "לרפאות"]) ∧
    (lessons true 1 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MedicalCostsWithDamage
