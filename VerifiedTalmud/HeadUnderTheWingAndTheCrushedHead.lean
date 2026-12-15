import VerifiedTalmud.Catalog
/-! 4a:6–7. The first flag marks that the Jew hid the birds under his garment, the second that the head was crushed. If the Samaritan could see which bird it was, his eating it would prove nothing. The Jew crushes the head, so no mark can be recognized; only when hidden and crushed does the test prove the slaughter. -/
namespace Talmud.HeadUnderTheWingAndTheCrushedHead
open Catalog

def paragraph6 : List String := ["אמר", "רב", "מנשה", "(סימן", "מכני\"ס", "איזמ\"ל", "בזכרי\"ם)", "במכניסן", "תחת", "כנפיו"]
def paragraph7 : List String := ["ודלמא", "סימנא", "הוה", "יהיב", "ליה", "בגויה", "אמר", "רב", "משרשיא", "דממסמס", "ליה", "מסמוסי"]

def words : List String := paragraph6 ++ paragraph7
abbrev provesSlaughter (hiddenUnderWing crushed : Bool) : Bool := hiddenUnderWing && crushed
abbrev firstAnswer : Person := «rav-menashe»
abbrev secondAnswer : Person := «rav-mesharshiya»

def inPassage (p : Person) : Bool :=
  if p = «rav-menashe» then decide ((words.drop 0).take 3 = ["אמר", "רב", "מנשה"]) else
  if p = «rav-mesharshiya» then decide ((words.drop 16).take 3 = ["אמר", "רב", "משרשיא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-menashe» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 7).take 3 = ["במכניסן", "תחת", "כנפיו"]) ∧
    (firstAnswer = «rav-menashe» ∧ provesSlaughter false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-menashe» = true ∧
     inPassage «rav-mesharshiya» = true ∧
     (words.drop 19).take 3 = ["דממסמס", "ליה", "מסמוסי"]) ∧
    (secondAnswer = «rav-mesharshiya» ∧ provesSlaughter true true = true ∧ provesSlaughter h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.HeadUnderTheWingAndTheCrushedHead
