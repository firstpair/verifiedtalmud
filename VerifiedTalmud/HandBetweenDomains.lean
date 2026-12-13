import VerifiedTalmud.Catalog
/-! 3b:3. Abaye excludes two domain identifications for the extended hand without yet deciding any third classification. -/
namespace Talmud.HandBetweenDomains
open Catalog

def words : List String := ["אמר", "אביי", "פשיטא", "לי", "ידו", "של", "אדם", "אינה", "לא", "כר\"ה", "ולא", "כרה\"י", "כר\"ה", "לא", "דמיא", "מידו", "דעני", "כרה\"י", "לא", "דמיא", "מידו", "דבע\"ה"]

def named (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  false
def compatible (pub priv : Bool) := !pub && !priv

theorem doubleExclusion (a b : Bool) :
    named «abaye» = true ∧
    (words.drop 4).take 8 = ["ידו", "של", "אדם", "אינה", "לא", "כר\"ה", "ולא", "כרה\"י"] ∧
    (compatible a b = true ↔ a = false ∧ b = false) := by
  cases a <;> cases b <;> decide

theorem noBinary (p : Bool) :
    named «abaye» = true ∧
    (words.drop 15).take 2 = ["מידו", "דעני"] ∧
    (words.drop 20).take 2 = ["מידו", "דבע\"ה"] ∧
    (compatible p (!p) = false) := by
  cases p <;> decide

end Talmud.HandBetweenDomains
