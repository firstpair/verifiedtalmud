import VerifiedTalmud.Catalog
/-! 8a:5. The flag says whether he proposed it. “Arise, go forth into the plain.” -/
namespace Talmud.LetUsRiseEarly
open Catalog

def words : List String := ["א''ר", "גידל", "א''ר", "האומר", "לחבירו", "נשכים", "ונשנה", "פרק", "זה", "עליו", "להשכים", "שנאמר", "(יחזקאל", "ג", "כב-כג)", "ויאמר", "אלי", "(בן", "אדם)", "קום", "צא", "אל", "הבקעה", "ושם", "אדבר", "אותך", "ואצא", "אל", "הבקעה", "והנה", "שם", "כבוד", "ה'", "עומד"]

abbrev mustRise2968 (proposed : Bool) : Bool := proposed

def inPassage (p : Person) : Bool :=
  if p = «rav-giddel» then decide ((words.drop 0).take 2 = ["א''ר", "גידל"]) else
  false

theorem textualCase  :
    (inPassage «rav-giddel» = true ∧
     (words.drop 3).take 8 = ["האומר", "לחבירו", "נשכים", "ונשנה", "פרק", "זה", "עליו", "להשכים"]) ∧
    (mustRise2968 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-giddel» = true ∧
     (words.drop 19).take 4 = ["קום", "צא", "אל", "הבקעה"]) ∧
    (mustRise2968 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LetUsRiseEarly
