import VerifiedTalmud.Catalog
/-! 20:2:4. The first flag marks mixing, the second cooking. Mixing it is allowed; cooking is not, an assumption beyond the text. One each: wine, honey and pepper, three ingredients. Rebbi Yasa (יסא) is taken to be rabbi-assi; the catalog has no separate Jerusalem entry. -/
namespace Talmud.HoneyWineOfThreeIngredients
open Catalog

def words : List String := ["וְעוֹשִׂין", "יֵינוּמֵילִין", "בַּשַּׁבָּת.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "יַיִן", "וּדְבַשׁ", "וּפִילְפְלִין."]

abbrev allowedOnSabbath (mixing cooking : Bool) := mixing && !cooking
abbrev ingredients (wine honey pepper : Nat) : Nat := wine + honey + pepper

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 3).take 3 = ["רִבִּי", "יָסָא", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 0).take 3 = ["וְעוֹשִׂין", "יֵינוּמֵילִין", "בַּשַּׁבָּת."]) ∧
    (allowedOnSabbath true false = true ∧ allowedOnSabbath m true = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 8).take 3 = ["יַיִן", "וּדְבַשׁ", "וּפִילְפְלִין."]) ∧
    (ingredients 1 1 1 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HoneyWineOfThreeIngredients
