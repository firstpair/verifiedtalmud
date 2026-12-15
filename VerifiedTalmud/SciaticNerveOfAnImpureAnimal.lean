import VerifiedTalmud.Catalog
/-! 100b:14–15. The first flag marks that the nerve was forbidden to the sons of Jacob, the second that impure animals were still permitted then. Both hold, so the nerve prohibition came first. He is the Tanna Rabbi Yehuda bar Ilai. Two: one for the sciatic nerve and one for the impure animal. -/
namespace Talmud.SciaticNerveOfAnImpureAnimal
open Catalog

def paragraph14 : List String := ["דיקא", "נמי", "דקתני", "א\"ר", "יהודה", "והלא", "מבני", "יעקב", "נאסר", "גיד", "הנשה", "ועדיין", "בהמה", "טמאה", "מותרת", "להם"]
def paragraph15 : List String := ["גופא", "האוכל", "גיד", "הנשה", "של", "בהמה", "טמאה", "רבי", "יהודה", "מחייב", "שתים"]

def words : List String := paragraph14 ++ paragraph15
abbrev lashSets (nerveForbidden impureForbidden : Bool) : Nat := (if nerveForbidden then 1 else 0) + (if impureForbidden then 1 else 0)
abbrev nerveFirst (sonsOfJacob impureStillPermitted : Bool) : Bool := sonsOfJacob && impureStillPermitted

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 5).take 11 = ["והלא", "מבני", "יעקב", "נאסר", "גיד", "הנשה", "ועדיין", "בהמה", "טמאה", "מותרת", "להם"]) ∧
    (nerveFirst true i = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 4 = ["רבי", "יהודה", "מחייב", "שתים"]) ∧
    (lashSets true true = n → n = 2) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [lashSets] at h
  omega

end Talmud.SciaticNerveOfAnImpureAnimal
