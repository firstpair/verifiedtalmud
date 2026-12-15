import VerifiedTalmud.Catalog
/-! 24a:3. It is a carcass (nevela), not merely a tereifa. The flags mark removal of the thigh and of its recess; only both together make it a carcass. The difference concerning Rabbi Elazar’s statement is between Rabbi Yannai and Rabbi Yoḥanan (Rabbi Elazar is read as ben Pedat, the Amora; his name is written out in the second occurrence). -/
namespace Talmud.ThighAndItsRecess
open Catalog

def words : List String := ["בין", "ר'", "ינאי", "לר'", "יוחנן", "איכא", "בינייהו", "דר\"א", "דאמר", "רבי", "אלעזר", "ניטל", "ירך", "וחלל", "שלה", "נבלה"]

abbrev isNevela (thighRemoved recessRemoved : Bool) : Bool := thighRemoved && recessRemoved
abbrev disputant (p : Person) : Bool := decide (p = «rabbi-yannai») || decide (p = «rabbi-yochanan-b-napacha»)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yannai» then decide ((words.drop 0).take 3 = ["בין", "ר'", "ינאי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["לר'", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 8).take 3 = ["דאמר", "רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 8).take 8 = ["דאמר", "רבי", "אלעזר", "ניטל", "ירך", "וחלל", "שלה", "נבלה"]) ∧
    (isNevela true true = true ∧ isNevela true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 7 = ["בין", "ר'", "ינאי", "לר'", "יוחנן", "איכא", "בינייהו"]) ∧
    (∀ p : Person, disputant p = true → p = «rabbi-yannai» ∨ p = «rabbi-yochanan-b-napacha») := by
  refine ⟨by decide, ?_⟩
  intro p h
  simp [disputant] at h
  exact h

end Talmud.ThighAndItsRecess
