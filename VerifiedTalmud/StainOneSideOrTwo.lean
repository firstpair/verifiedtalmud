import VerifiedTalmud.Catalog
/-! 114a:5. A true flag means the stain shows on both sides of the cloth. Rabbi Yishmael treats a stain on one side as interposing too. -/
namespace Talmud.StainOneSideOrTwo
open Catalog

def words : List String := ["תנן", "התם", "רבב", "על", "המרדע", "חוצץ", "רשב\"ג", "אומר", "עד", "כאיסר", "האיטלקי", "ועל", "הבגדים", "מצד", "אחד", "אינו", "חוצץ", "משני", "צדדין", "חוצץ", "רבי", "יהודה", "אומר", "משום", "רבי", "ישמעאל", "אף", "מצד", "אחד", "חוצץ"]

abbrev firstView (bothSides : Bool) := bothSides
abbrev yishmaelView (_bothSides : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["רבי", "יהודה", "אומר"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 25).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 13).take 7 = ["מצד", "אחד", "אינו", "חוצץ", "משני", "צדדין", "חוצץ"]) ∧
    (firstView b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 26).take 4 = ["אף", "מצד", "אחד", "חוצץ"]) ∧
    (firstView b ≠ yishmaelView b ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.StainOneSideOrTwo
