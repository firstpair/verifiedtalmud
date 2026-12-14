import VerifiedTalmud.Catalog
/-! 27a:7. Use equal ladles. Two are ordinary wine and one is teruma, so the ordinary wine is the majority. Each later round adds one ladle and removes one. -/
namespace Talmud.TerumaWineDilution
open Catalog

def words : List String := ["רב", "הונא", "בריה", "דרב", "יהושע", "כי", "מתרמי", "ליה", "חמרא", "דתרומה", "הוה", "רמי", "תרי", "נטלי", "דחולין", "וחדא", "נטלא", "דתרומה", "ושקיל", "חד", "מיכן", "ואילך", "רמי", "חדא", "ושקיל", "חדא"]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 1).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (h t : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 12).take 8 = ["תרי", "נטלי", "דחולין", "וחדא", "נטלא", "דתרומה", "ושקיל", "חד"]) ∧
    (h = 2 → t = 1 → t < h ∧ h + t - 1 = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 20).take 6 = ["מיכן", "ואילך", "רמי", "חדא", "ושקיל", "חדא"]) ∧
    (n + 1 - 1 = n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TerumaWineDilution
