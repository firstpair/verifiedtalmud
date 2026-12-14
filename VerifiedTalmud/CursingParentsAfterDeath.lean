import VerifiedTalmud.Catalog
/-! 85b:6–7. The first flag says the phrase his father and his mother is redundant; the second that another verse teaches the rule. The extra phrase includes cursing after death against the a fortiori from striking. The phrase is redundant only for Rabbi Yonatan. Rabbi Yoshiya needs another source, which the Gemara goes on to find. -/
namespace Talmud.CursingParentsAfterDeath
open Catalog

def paragraph6 : List String := ["ת\"ל", "אביו", "ואמו", "קלל", "לאחר", "מיתה"]
def paragraph7 : List String := ["הניחא", "לר'", "יונתן", "דמייתר", "ליה", "קרא", "אביו", "ואמו", "אלא", "לר'", "יאשיה", "מאי", "איכא", "למימר"]

def words : List String := paragraph6 ++ paragraph7
abbrev derivesAfterDeath (phraseRedundant otherSource : Bool) := phraseRedundant || otherSource

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonatan» then decide ((words.drop 8).take 2 = ["יונתן", "דמייתר"]) else
  if p = «rabbi-yoshiah» then decide ((words.drop 16).take 2 = ["יאשיה", "מאי"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 1).take 5 = ["אביו", "ואמו", "קלל", "לאחר", "מיתה"]) ∧
    (derivesAfterDeath true o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yonatan» = true ∧
     inPassage «rabbi-yoshiah» = true ∧
     (words.drop 16).take 4 = ["יאשיה", "מאי", "איכא", "למימר"]) ∧
    (derivesAfterDeath false o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.CursingParentsAfterDeath
