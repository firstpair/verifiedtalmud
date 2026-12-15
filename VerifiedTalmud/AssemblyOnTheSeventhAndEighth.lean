import VerifiedTalmud.Catalog
/-! 9a:7. The shared word for assembly connects the seventh day of Passover with the eighth day of Sukkot. The flag selects Sukkot. Both assembly days allow a missed Festival offering to be made up. The predicate tests this opportunity on the assembly day alone. -/
namespace Talmud.AssemblyOnTheSeventhAndEighth
open Catalog

def words : List String := ["גמ׳", "מנהני", "מילי", "אמר", "רבי", "יוחנן", "משום", "רבי", "ישמעאל", "נאמר", "עצרת", "בשביעי", "של", "פסח", "ונאמר", "עצרת", "בשמיני", "של", "חג", "מה", "להלן", "לתשלומין", "אף", "כאן", "לתשלומין"]

abbrev assemblyDay (sukkot : Bool) : Nat := if sukkot then 8 else 7
abbrev makeUp (sukkot : Bool) (day : Nat) (missed : Bool) := missed && decide (day = assemblyDay sukkot)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["רבי", "יוחנן"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 9).take 10 = ["נאמר", "עצרת", "בשביעי", "של", "פסח", "ונאמר", "עצרת", "בשמיני", "של", "חג"]) ∧
    (assemblyDay false = 7 ∧ assemblyDay true = 8) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 19).take 6 = ["מה", "להלן", "לתשלומין", "אף", "כאן", "לתשלומין"]) ∧
    (makeUp true 8 m = makeUp false 7 m ∧ makeUp true 8 m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.AssemblyOnTheSeventhAndEighth
