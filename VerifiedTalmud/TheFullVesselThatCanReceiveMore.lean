import VerifiedTalmud.Catalog
/-! 46a:13. Rabbi Zeira and Rabbi Ḥanina bar Pappa are alternative attributions. The continuation on 46b contrasts the capacity of an ordinary vessel with the ability to receive more learning. The homily reverses the vessel image. Previous learning enables further reception in the second case. This expresses the comparison as taught. -/
namespace Talmud.TheFullVesselThatCanReceiveMore
open Catalog

def words : List String := ["ואמר", "ר'", "זירא", "ואיתימא", "ר'", "חנינא", "בר", "פפא", "בא", "וראה", "שלא", "כמדת", "הקב\"ה", "מדת", "בשר", "ודם", "מדת", "בשר", "ודם", "כלי", "ריקן"]

abbrev accepts917 (learning full : Bool) := if learning then full else !full

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 1 = ["זירא"]) else
  if p = «rabbi-hanina-b-pappa» then decide ((words.drop 5).take 3 = ["חנינא", "בר", "פפא"]) else
  false

theorem textualCase (full : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 0).take 8 = ["ואמר", "ר'", "זירא", "ואיתימא", "ר'", "חנינא", "בר", "פפא"] ∧
     (words.drop 16).take 5 = ["מדת", "בשר", "ודם", "כלי", "ריקן"]) ∧
    (accepts917 false full = true ↔ full = false) := by
  refine ⟨by decide, ?_⟩
  cases full <;> decide

theorem consequence (full : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-hanina-b-pappa» = true ∧
     (words.drop 8).take 8 = ["בא", "וראה", "שלא", "כמדת", "הקב\"ה", "מדת", "בשר", "ודם"]) ∧
    (accepts917 true full ≠ accepts917 false full) := by
  refine ⟨by decide, ?_⟩
  cases full <;> decide

end Talmud.TheFullVesselThatCanReceiveMore
