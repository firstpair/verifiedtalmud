import VerifiedTalmud.Catalog
/-! 8:2:5–6. The Rabbis count the person seated in the cart. Rebbi Meir excludes the rider. The flag selects his view. The edition understands the numbers as horses per carriage. Pharaoh increases the pair to three and the subsequent kingdom adds one more. -/
namespace Talmud.CartWeightAndChangingTeams
open Catalog

def paragraph5 : List String := ["הַיּוֹשֵׁב", "בְּקָרוֹן", "רַבָּנִין", "אָמְרִין", "מִשְׁקָל", "הוּא", "רִבִּי", "מֵאִיר", "אָמַר", "אֵינוֹ", "מִשְׁקָל."]
def paragraph6 : List String := ["בָּרִאשׁוֹנָה", "לֹא", "הָיוּ", "אֶלָּא", "שְׁתַּיִם", "דִּכְתִיב", "וַיַּרְכֵּב", "אוֹתוֹ", "בְּמִרְכֶּבֶת", "הַמִּשְׁנֶה", "אֲשֶׁר", "לוֹ.", "עָמַד", "פַּרְעֹה", "וְעָשָׂה", "שָׁלֹשׁ", "דִּכְתִיב", "וְשָׁלִישִׁים", "עַל", "כּוּלּוֹ.", "עָמְדָה", "מַלְכוּת", "הָרִשְׁעָה", "וְעָשָׂה", "אוֹתָן", "אַרְבָּעָה."]

def words : List String := paragraph5 ++ paragraph6
abbrev countsAsWeight (meir : Bool) := !meir
abbrev teams : List Nat := [2,3,4]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 6).take 2 = ["רִבִּי", "מֵאִיר"]) else
  if p = «pharaoh» then decide ((words.drop 24).take 1 = ["פַּרְעֹה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 0).take 11 = ["הַיּוֹשֵׁב", "בְּקָרוֹן", "רַבָּנִין", "אָמְרִין", "מִשְׁקָל", "הוּא", "רִבִּי", "מֵאִיר", "אָמַר", "אֵינוֹ", "מִשְׁקָל."]) ∧
    (countsAsWeight false = true ∧ countsAsWeight true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     inPassage «pharaoh» = true ∧
     (words.drop 11).take 5 = ["בָּרִאשׁוֹנָה", "לֹא", "הָיוּ", "אֶלָּא", "שְׁתַּיִם"] ∧
     (words.drop 23).take 4 = ["עָמַד", "פַּרְעֹה", "וְעָשָׂה", "שָׁלֹשׁ"] ∧
     (words.drop 34).take 3 = ["וְעָשָׂה", "אוֹתָן", "אַרְבָּעָה."]) ∧
    (teams[1]? = some 3 ∧ teams.zip (teams.drop 1) = [(2,3),(3,4)]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CartWeightAndChangingTeams
