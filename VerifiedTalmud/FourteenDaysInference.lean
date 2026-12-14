import VerifiedTalmud.Catalog
/-! 111a:5. Take the seven days of the verse addressed to Moses and the fourteen proposed by the a fortiori argument. Subtract the stated period from the proposed one. Whether the inference is then limited is not decided in this paragraph. -/
namespace Talmud.FourteenDaysInference
open Catalog

def words : List String := ["דתניא", "מדין", "קל", "וחומר", "כיצד", "(במדבר", "יב,", "יד)", "ויאמר", "ה'", "אל", "משה", "ואביה", "ירק", "ירק", "בפניה", "הלא", "תכלם", "שבעת", "ימים", "קל", "וחומר", "לשכינה", "ארבעה", "עשר"]

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 11).take 1 = ["משה"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 18).take 7 = ["שבעת", "ימים", "קל", "וחומר", "לשכינה", "ארבעה", "עשר"]) ∧
    (d = 7 → 2*d = 14) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s f : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 16).take 4 = ["הלא", "תכלם", "שבעת", "ימים"]) ∧
    (s = 14 → f = 7 → s - f = f) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.FourteenDaysInference
