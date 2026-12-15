import VerifiedTalmud.Catalog
/-! 20a:9. The flags mark Rav’s view, a city singled out, and that it received rain. A city singled out without rain is under a curse on any view. Rav Yehuda says in Rav’s name that both portions are a curse: the one rained upon receives destructive rain. Without his view the portion rained upon would not count as cursed. -/
namespace Talmud.BothPortionsAreACurse
open Catalog

def words : List String := ["וכן", "עיר", "שלא", "ירדו", "עליה", "גשמים", "כו':", "אמר", "רב", "יהודה", "אמר", "רב", "ושתיהן", "לקללה"]

abbrev cursed (ravView singledOut rained : Bool) : Bool := singledOut && (ravView || !rained)
abbrev speaker : Person := «rav-yehudah-b-yechezkel»
abbrev source : Person := «rav»

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["רב", "יהודה"]) else
  if p = «rav» then decide ((words.drop 8).take 1 = ["רב"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 6 = ["וכן", "עיר", "שלא", "ירדו", "עליה", "גשמים"]) ∧
    (cursed v true false = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 12).take 2 = ["ושתיהן", "לקללה"]) ∧
    (speaker = «rav-yehudah-b-yechezkel» ∧ source = «rav» ∧ cursed true true true = true ∧ cursed false true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BothPortionsAreACurse
