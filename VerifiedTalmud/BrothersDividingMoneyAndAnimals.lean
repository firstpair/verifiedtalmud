import VerifiedTalmud.Catalog
/-! 56b:11–14. The flags record whether they divided the money and whether they divided the animals of the estate. Rabbi Yirmeya lists four cases; these are the third and fourth. -/
namespace Talmud.BrothersDividingMoneyAndAnimals
open Catalog

def paragraph11 : List String := ["א\"ר", "ירמיה", "פעמים", "שחייבין", "בזה", "ובזה", "ופעמים", "שפטורין", "מזה", "ומזה", "פעמים", "שחייבין", "בקלבון", "ופטורין", "ממעשר", "בהמה", "ופעמים", "שחייבין", "במעשר", "בהמה", "ופטורין", "מן", "הקלבון"]
def paragraph12 : List String := ["חייבין", "בזה", "ובזה", "שחלקו", "בכספים", "ולא", "חלקו", "בבהמה", "פטורין", "מזה", "ומזה", "שחלקו", "בבהמה", "ולא", "חלקו", "בכספים"]
def paragraph13 : List String := ["חייבין", "בקלבון", "ופטורין", "ממעשר", "בהמה", "שחלקו", "בזה", "ובזה"]
def paragraph14 : List String := ["חייבין", "במעשר", "בהמה", "ופטורין", "מן", "הקלבון", "שלא", "חלקו", "בזה", "ובזה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev premium (dividedMoney dividedAnimals : Bool) := dividedMoney || (dividedMoney && dividedAnimals)
abbrev animalTithe (dividedMoney dividedAnimals : Bool) := !dividedAnimals || (dividedMoney && !dividedAnimals)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["ירמיה", "פעמים"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 26).take 5 = ["שחלקו", "בכספים", "ולא", "חלקו", "בבהמה"]) ∧
    (premium true false = true ∧ animalTithe true false = true ∧ premium false true = false ∧ animalTithe false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m a : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 53).take 4 = ["שלא", "חלקו", "בזה", "ובזה"]) ∧
    (premium m a = m ∧ animalTithe m a = !a) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases a <;> decide

end Talmud.BrothersDividingMoneyAndAnimals
