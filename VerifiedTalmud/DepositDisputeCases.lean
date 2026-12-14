import VerifiedTalmud.Catalog
/-! 18b:10. The first proposal gives Rabbi Akiva a case of two depositors and Rabbi Tarfon a case of one. The flags record two depositors and a shepherd as keeper. The other agreed case, one depositor with a householder, follows the rule about burden of proof. -/
namespace Talmud.DepositDisputeCases
open Catalog

def words : List String := ["אלא", "במאי", "פליגי", "ר'", "עקיבא", "פליג", "בשנים", "שהפקידו", "אצל", "רועה", "שמניח", "רועה", "ומסתלק", "ור'", "טרפון", "פליג", "באחד", "שהפקיד", "אצל", "בעל", "הבית", "אמר", "רבא", "ואיתימא", "רב", "פפא", "הכל", "מודים", "בשנים", "שהפקידו", "אצל", "רועה", "שמניח", "רועה", "ביניהם", "ומסתלק", "ובאחד", "שהפקיד", "אצל", "בעל", "הבית", "שהמוציא", "מחבירו", "עליו", "הראיה"]

abbrev shepherdLeaves (two shepherd : Bool) := two && shepherd

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 4).take 1 = ["עקיבא"]) else
  if p = «rabbi-tarfon» then decide ((words.drop 14).take 1 = ["טרפון"]) else
  if p = «rava» then decide ((words.drop 21).take 2 = ["אמר", "רבא"]) else
  if p = «rav-pappa» then decide ((words.drop 23).take 3 = ["ואיתימא", "רב", "פפא"]) else
  false

theorem textualCase (a t : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 4).take 4 = ["עקיבא", "פליג", "בשנים", "שהפקידו"] ∧
     (words.drop 14).take 4 = ["טרפון", "פליג", "באחד", "שהפקיד"]) ∧
    (a = 2 → t = 1 → a - t = 1 ∧ a + t = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (t s : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-tarfon» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 26).take 10 = ["הכל", "מודים", "בשנים", "שהפקידו", "אצל", "רועה", "שמניח", "רועה", "ביניהם", "ומסתלק"]) ∧
    (shepherdLeaves t s = true ↔ t = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases s <;> decide

end Talmud.DepositDisputeCases
