import VerifiedTalmud.Catalog
/-! 14b:6. The flags mark a non-priest slaughterer and that the rite is dispensable. Rabbi Zeira citing Rav: invalid, even though slaughter is generally valid by a non-priest. The flags mark that “Elazar” and that “statute” are written. Both are written of the heifer: Elazar the priest performs it, and “statute” makes the detail indispensable. -/
namespace Talmud.RedHeiferSlaughteredByANonPriest
open Catalog

def words : List String := ["ולא", "והאמר", "ר'", "זירא", "אמר", "רב", "שחיטת", "פרה", "בזר", "פסולה", "ואמר", "רב", "עלה", "אלעזר", "וחוקה", "כתיב", "בה"]

abbrev heiferValid (nonPriest dispensable : Bool) : Bool := !nonPriest
abbrev mustBePriest (elazarWritten statuteWritten : Bool) : Bool := elazarWritten && statuteWritten

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 1).take 3 = ["והאמר", "ר'", "זירא"]) else
  if p = «rav» then decide ((words.drop 3).take 3 = ["זירא", "אמר", "רב"]) else
  if p = «elazar» then decide ((words.drop 12).take 3 = ["עלה", "אלעזר", "וחוקה"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «elazar» = true ∧
     (words.drop 6).take 4 = ["שחיטת", "פרה", "בזר", "פסולה"]) ∧
    (heiferValid true d = false ∧ heiferValid false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rav» = true ∧
     inPassage «elazar» = true ∧
     (words.drop 13).take 4 = ["אלעזר", "וחוקה", "כתיב", "בה"]) ∧
    (mustBePriest true true = true ∧ mustBePriest false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RedHeiferSlaughteredByANonPriest
