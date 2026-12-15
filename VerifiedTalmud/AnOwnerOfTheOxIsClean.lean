import VerifiedTalmud.Catalog
/-! 42a:10. The first flag marks a full exemption, the second that the mishna says “the owner of the ox is clean”. A full exemption would have been stated in those words, so it is consistent only if the mishna said so. The first flag marks Rabbi Yosei HaGelili’s view, the second payment for the offspring or for shame. He exempts the owner from these payments. -/
namespace Talmud.AnOwnerOfTheOxIsClean
open Catalog

def words : List String := ["וכ\"ת", "ה\"נ", "אי", "הכי", "ליתני", "בעל", "השור", "נקי", "רבי", "יוסי", "הגלילי", "אומר", "פטור", "מדמי", "ולדות", "ומבושת"]

abbrev consistent (fullyExempt saysClean : Bool) : Bool := !fullyExempt || saysClean
abbrev exemptFrom (yoseiView offspringOrShame : Bool) : Bool := yoseiView && offspringOrShame

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 8).take 3 = ["רבי", "יוסי", "הגלילי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 2).take 6 = ["אי", "הכי", "ליתני", "בעל", "השור", "נקי"]) ∧
    (consistent true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 8).take 8 = ["רבי", "יוסי", "הגלילי", "אומר", "פטור", "מדמי", "ולדות", "ומבושת"]) ∧
    (exemptFrom true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.AnOwnerOfTheOxIsClean
