import VerifiedTalmud.Catalog
/-! 5:9:2. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.WagesInWine
open Catalog

def words : List String := ["הלכה:", "אוּמָּנִין", "יִשְׂרָאֵל", "כול׳.", "וְאֵין", "אָסוּר", "מִשּׁוּם", "יַיִן", "נֶסֶךְ.", "תַּנֵּי", "בַר", "קַפָּרָא.", "בִּמְשַׁלֵּחַ", "בַּבָּתִּים."]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «bar-kappara» then atWords ["בַר", "קַפָּרָא."] else
  []

theorem premise :
    witness «bar-kappara» = [10] ∧
    atWords ["אוּמָּנִין", "יִשְׂרָאֵל"] = [1] ∧
    atWords ["וְאֵין", "אָסוּר", "מִשּׁוּם", "יַיִן", "נֶסֶךְ."] = [4] := by decide

theorem analysis :
    witness «bar-kappara» = [10] ∧
    atWords ["תַּנֵּי", "בַר", "קַפָּרָא."] = [9] ∧
    atWords ["בִּמְשַׁלֵּחַ", "בַּבָּתִּים."] = [12] := by decide

end Talmud.WagesInWine
