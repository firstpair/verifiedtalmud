import VerifiedTalmud.Catalog
/-! 56b:15. For brothers who resume partnership after partition, actual division of the money triggers the premium and division of the animals removes the tithe in this account. Solve for the unique double exemption. The rejected proposal treats distribution of the animals as sufficient evidence of impending division of money. Only the mixed case under discussion would change under that proposal. -/
namespace Talmud.SeparatePartitionsOfFlockAndFunds
open Catalog

def words : List String := ["פשיטא", "חלקו", "בבהמה", "ולא", "חלקו", "בכספים", "איצטריכא", "ליה", "סד\"א", "כיון", "דחלקו", "בבהמה", "גלו", "דעתייהו", "דלמיפלג", "קיימי", "וליחייבו", "בקלבון", "קמ\"ל"]
def context56bp11 : List String := ["א\"ר", "ירמיה", "פעמים", "שחייבין", "בזה", "ובזה", "ופעמים", "שפטורין", "מזה", "ומזה", "פעמים", "שחייבין", "בקלבון", "ופטורין", "ממעשר", "בהמה", "ופעמים", "שחייבין", "במעשר", "בהמה", "ופטורין", "מן", "הקלבון"]
def context56bp12 : List String := ["חייבין", "בזה", "ובזה", "שחלקו", "בכספים", "ולא", "חלקו", "בבהמה", "פטורין", "מזה", "ומזה", "שחלקו", "בבהמה", "ולא", "חלקו", "בכספים"]
def context56bp13 : List String := ["חייבין", "בקלבון", "ופטורין", "ממעשר", "בהמה", "שחלקו", "בזה", "ובזה"]
def context56bp14 : List String := ["חייבין", "במעשר", "בהמה", "ופטורין", "מן", "הקלבון", "שלא", "חלקו", "בזה", "ובזה"]


def duties (moneyDivided flockDivided : Bool) := (moneyDivided, !flockDivided)
def ifIntentCounted (money flock : Bool) := duties (money || flock) flock

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((context56bp11.drop 1).take 1 = ["ירמיה"]) else
  false

theorem independent (money animals : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (context56bp12.drop 8).take 8 = ["פטורין", "מזה", "ומזה", "שחלקו", "בבהמה", "ולא", "חלקו", "בכספים"] ∧
     (context56bp13.drop 5).take 3 = ["שחלקו", "בזה", "ובזה"] ∧
     (context56bp14.drop 6).take 4 = ["שלא", "חלקו", "בזה", "ובזה"] ∧
     (words.drop 1).take 5 = ["חלקו", "בבהמה", "ולא", "חלקו", "בכספים"]) ∧
    (duties money animals = (false,false) ↔ money = false ∧ animals = true) := by
  refine ⟨by decide, ?_⟩
  cases money <;> cases animals <;> decide

theorem intention (money animals : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 12).take 7 = ["גלו", "דעתייהו", "דלמיפלג", "קיימי", "וליחייבו", "בקלבון", "קמ\"ל"]) ∧
    (ifIntentCounted money animals ≠ duties money animals ↔ money = false ∧ animals = true) := by
  refine ⟨by decide, ?_⟩
  cases money <;> cases animals <;> decide

end Talmud.SeparatePartitionsOfFlockAndFunds
