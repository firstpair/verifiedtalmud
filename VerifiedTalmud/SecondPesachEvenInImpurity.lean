import VerifiedTalmud.Catalog
/-! 51a:7. The first flag marks Rabbi Yehuda’s view (rabbi-yehudah-b-ilai), the second purity. Rabbi Yehuda reads “according to all the statute of the Paschal offering” (Numbers 9:12) as allowing it even in impurity. The Torah gave him a second chance (chances = 2) to bring it in purity; if he did not merit it, he brings it in impurity. -/
namespace Talmud.SecondPesachEvenInImpurity
open Catalog

def words : List String := ["ורבי", "יהודה", "אמר", "לך", "אמר", "קרא", "(במדבר", "ט,", "יב)", "ככל", "חקת", "הפסח", "יעשו", "אותו", "ואפילו", "בטומאה", "התורה", "החזירה", "עליו", "לעשותו", "בטהרה", "לא", "זכה", "יעשנו", "בטומאה"]

abbrev mayBring (yehudaView pure : Bool) : Bool := pure || yehudaView
abbrev chances : Nat := 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 3 = ["ורבי", "יהודה", "אמר"]) else
  false

theorem textualCase (y p : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 14).take 2 = ["ואפילו", "בטומאה"]) ∧
    (mayBring y p = true ↔ (y = true ∨ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 9 = ["התורה", "החזירה", "עליו", "לעשותו", "בטהרה", "לא", "זכה", "יעשנו", "בטומאה"]) ∧
    (chances = 2 ∧ mayBring true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SecondPesachEvenInImpurity
