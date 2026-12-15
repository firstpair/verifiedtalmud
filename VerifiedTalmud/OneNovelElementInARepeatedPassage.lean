import VerifiedTalmud.Catalog
/-! 3a:20. Model the school of Rabbi Yishmael’s principle by counting repeated and new details independently. Assume there already is a repetition. Test explanatory sufficiency without assigning new laws to each repeated detail. -/
namespace Talmud.OneNovelElementInARepeatedPassage
open Catalog

def words : List String := ["לכדתנא", "דבי", "רבי", "ישמעאל", "דתנא", "דבי", "רבי", "ישמעאל", "כל", "פרשה", "שנאמרה", "ונישנית", "לא", "נישנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]

abbrev explained (repeated novel : Nat) := 0 < repeated ∧ 0 < novel

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 2 = ["רבי", "ישמעאל"]) else
  false

theorem textualCase (r : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 8).take 11 = ["כל", "פרשה", "שנאמרה", "ונישנית", "לא", "נישנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]) ∧
    (0 < r → explained r 1) := by
  refine ⟨by decide, ?_⟩
  unfold explained; omega

theorem consequence (r k n : Nat) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 12).take 7 = ["לא", "נישנית", "אלא", "בשביל", "דבר", "שנתחדש", "בה"]) ∧
    (0 < r → (explained (r+k) n ↔ explained r n)) := by
  refine ⟨by decide, ?_⟩
  unfold explained; omega

end Talmud.OneNovelElementInARepeatedPassage
