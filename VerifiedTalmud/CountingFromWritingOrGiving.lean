import VerifiedTalmud.Catalog
/-! 18a:8. Three acted from the time of writing and two from the time of giving. Rav Kahana is counted but not linked to a catalog entry because several sages bear the name. The three months are those a divorced woman waits before remarrying, the subject of this passage. The first input chooses the starting point; the halakha counts from the writing. -/
namespace Talmud.CountingFromWritingOrGiving
open Catalog

def words : List String := ["רב", "כהנא", "ורב", "פפי", "ורב", "אשי", "עבדי", "משעת", "כתיבה", "רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "עבדי", "משעת", "נתינה", "והלכתא", "משעת", "כתיבה"]

abbrev waited (fromWriting : Bool) (sinceWriting sinceGiving : Nat) : Bool := if fromWriting then 3 ≤ sinceWriting else 3 ≤ sinceGiving

def inPassage (p : Person) : Bool :=
  if p = «rav-pappi» then decide ((words.drop 2).take 2 = ["ורב", "פפי"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 3 = ["ורב", "אשי", "עבדי"]) else
  if p = «rav-pappa» then decide ((words.drop 9).take 4 = ["רב", "פפא", "ורב", "הונא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 11).take 5 = ["ורב", "הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (w g : Nat) :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 0).take 9 = ["רב", "כהנא", "ורב", "פפי", "ורב", "אשי", "עבדי", "משעת", "כתיבה"] ∧
     (words.drop 9).take 10 = ["רב", "פפא", "ורב", "הונא", "בריה", "דרב", "יהושע", "עבדי", "משעת", "נתינה"]) ∧
    (w = 3 → g = 2 → w + g = 5) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav-pappi» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 19).take 3 = ["והלכתא", "משעת", "כתיבה"]) ∧
    (waited true 3 0 = true ∧ waited false 3 0 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CountingFromWritingOrGiving
