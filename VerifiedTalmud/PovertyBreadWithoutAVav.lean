import VerifiedTalmud.Catalog
/-! 36a:6. The first flag marks that the word is written without a vav, the second Rabbi Akiva’s reading. Written oni without a vav, it means poverty: the matza must be bread of poverty. The first flag marks a spelling with a vav, the second that one reads it so. The mourning reading would need oni with a vav, which is not written. -/
namespace Talmud.PovertyBreadWithoutAVav
open Catalog

def words : List String := ["מאי", "טעמא", "דר'", "עקיבא", "מי", "כתיב", "לחם", "עוני", "עני", "כתיב"]

abbrev povertyBread (withoutVav akivaReads : Bool) : Bool := withoutVav && akivaReads
abbrev mournerReading (withVav reads : Bool) : Bool := withVav && reads

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 3).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 8).take 2 = ["עני", "כתיב"]) ∧
    (povertyBread true a = a ∧ povertyBread false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 4).take 4 = ["מי", "כתיב", "לחם", "עוני"]) ∧
    (mournerReading false r = false ∧ mournerReading true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.PovertyBreadWithoutAVav
