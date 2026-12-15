import VerifiedTalmud.Catalog
/-! 45b:24. Rav Huna: God acquired them and gave them to the priest; flags: they were sanctified, they were given over. The verse does not say “to God and to the priest” but “to God for the priest”: one gift, not two shares. -/
namespace Talmud.HolyToGodForThePriest
open Catalog

def words : List String := ["ור\"ע", "מי", "כתיב", "קדש", "יהיו", "לה'", "ולכהן", "לה'", "לכהן", "כתיב", "כדרב", "הונא", "דאמר", "רב", "הונא", "קנאו", "השם", "ונתנו", "לכהן:"]

abbrev priestGets (sanctified givenOver : Bool) : Bool := sanctified && givenOver
abbrev recipients (andConnective : Bool) : Nat := if andConnective then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 0).take 1 = ["ור\"ע"]) else
  if p = «rav-huna» then decide ((words.drop 13).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 15).take 3 = ["קנאו", "השם", "ונתנו"]) ∧
    (priestGets true a = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 0).take 5 = ["ור\"ע", "מי", "כתיב", "קדש", "יהיו"]) ∧
    (recipients false = 1 ∧ recipients true = 2 ∧ priestGets true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HolyToGodForThePriest
