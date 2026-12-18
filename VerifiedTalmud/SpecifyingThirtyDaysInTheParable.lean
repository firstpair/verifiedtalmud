import VerifiedTalmud.Catalog
/-! 19b:11. Rav Aha son of Rava assigns the parable to Rabbi Yose son of Rabbi Yehuda at 19b:10. Compare the proposed exception with treating any intervening betrothal as decisive. The edition reads the parable as preserving the intervening betrothal even with an explicit delay. Compare a stated delay with silence about timing. -/
namespace Talmud.SpecifyingThirtyDaysInTheParable
open Catalog

def words : List String := ["מהו", "דתימא", "הא", "לא", "אמר", "לה", "לאחר", "שלשים", "יום", "קמ\"ל"]

def context19bp10 : List String := ["אלא", "אמר", "רב", "אחא", "בריה", "דרבא", "משל", "לר'", "יוסי", "בר'", "יהודה", "פשיטא"]
abbrev blocked2060 (intervening specified : Bool) := intervening && !specified
abbrev parable2060 (intervening _specified : Bool) := intervening
def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rava» then decide ((context19bp10.drop 2).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((context19bp10.drop 7).take 4 = ["לר'", "יוסי", "בר'", "יהודה"]) else
  false

theorem textualCase (i s : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 0).take 9 = ["מהו", "דתימא", "הא", "לא", "אמר", "לה", "לאחר", "שלשים", "יום"]) ∧
    (blocked2060 i s ≠ i ↔ i = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

theorem consequence (i s : Bool) :
    (inPassage «rav-aha-b-rava» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 6).take 4 = ["לאחר", "שלשים", "יום", "קמ\"ל"]) ∧
    (parable2060 i s = true ∧ blocked2060 i s = false ↔ i = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases s <;> decide

end Talmud.SpecifyingThirtyDaysInTheParable
