import VerifiedTalmud.Catalog
/-! 81a:9. He brings them but does not recite the declaration, as Rabba cites from Rabbi Meir; ownership of land is false for a single tree. Plain Rabba is taken to be Rabba bar Naḥmani; ר"מ is Rabbi Meir. The flag marks that he acquired land with the tree. The recitation depends on owning land, which one tree does not give. -/
namespace Talmud.OneTreeBringsButDoesNotRecite
open Catalog

def words : List String := ["מתיב", "רבה", "הקונה", "אילן", "אחד", "בתוך", "של", "חבירו", "מביא", "ואינו", "קורא", "לפי", "שלא", "קנה", "קרקע", "דברי", "ר\"מ", "תיובתא"]

abbrev brings (trees : Nat) : Bool := decide (trees ≥ 1)
abbrev recites (ownsLand : Bool) (trees : Nat) : Bool := ownsLand && decide (trees ≥ 1)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 2 = ["מתיב", "רבה"]) else
  if p = «rabbi-meir» then decide ((words.drop 16).take 1 = ["ר\"מ"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 8).take 3 = ["מביא", "ואינו", "קורא"]) ∧
    (brings 1 = true ∧ recites false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 4 = ["לפי", "שלא", "קנה", "קרקע"]) ∧
    (recites l 1 = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.OneTreeBringsButDoesNotRecite
