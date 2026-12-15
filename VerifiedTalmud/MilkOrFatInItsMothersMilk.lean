import VerifiedTalmud.Catalog
/-! 4a:15. The flag marks reading by the vocalization, the numbers the written and the vocalized reading. He asks whether anyone denies that the vocalization is authoritative: on that principle the reading is the vocalized one whatever the letters allow. Encode milk as 0 and fat as 1: the letters allow “fat”, but the vocalized “milk” is the law, so the reading is milk. -/
namespace Talmud.MilkOrFatInItsMothersMilk
open Catalog

def words : List String := ["מתקיף", "לה", "רב", "אחא", "בר", "יעקב", "מי", "איכא", "דלית", "לי'", "יש", "אם", "למקרא", "והתניא", "(שמות", "כג,", "יט)", "בחלב", "אמו", "יכול", "בחלב"]

abbrev reading (followsVocalization : Bool) (written vocalized : Nat) : Nat := if followsVocalization then vocalized else written

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 2).take 4 = ["רב", "אחא", "בר", "יעקב"]) else
  false

theorem textualCase (w v : Nat) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 6).take 7 = ["מי", "איכא", "דלית", "לי'", "יש", "אם", "למקרא"]) ∧
    (reading true w v = v) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     (words.drop 17).take 4 = ["בחלב", "אמו", "יכול", "בחלב"]) ∧
    (reading true 1 0 = 0 ∧ reading false 1 0 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MilkOrFatInItsMothersMilk
