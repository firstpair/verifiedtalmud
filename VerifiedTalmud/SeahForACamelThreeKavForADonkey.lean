import VerifiedTalmud.Catalog
/-! 6:4:1. A seah for a camel and three kav for a donkey; the definition counts in kav, taking a seah as six kav. The definition makes the renter liable once the addition reaches the allowance for the animal. -/
namespace Talmud.SeahForACamelThreeKavForADonkey
open Catalog

def words : List String := ["משנה:", "הַשּׂוֹכֵר", "אֶת", "הַחֲמוֹר", "לְהָבִיא", "עָלֶיהָ", "חִיטִּין", "וְהֵבִיא", "עָלֶיהָ", "שְׂעוֹרִין", "תְּבוּאָה", "וְהֵבִיא", "עָלֶיהָ", "תֶבֶן", "חַיָיב.", "וְכַמָּה", "יוֹסִיף", "עַל", "מַשָּׂאוֹ", "וִיהֵא", "חַיָיב.", "סוּמָּכוֹס", "אוֹמֵר", "מִשּׁוּם", "רִבִּי", "מֵאִיר", "סְאָה", "לַגָּמָל", "שְׁלֹשָׁה", "קַבִּין", "לַחֲמוֹר."]

abbrev allowanceKav (camel : Bool) : Nat := if camel then 6 else 3
abbrev liableForExtra (camel : Bool) (extraKav : Nat) : Bool := allowanceKav camel ≤ extraKav

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 21).take 2 = ["סוּמָּכוֹס", "אוֹמֵר"]) else
  if p = «rabbi-meir» then decide ((words.drop 23).take 3 = ["מִשּׁוּם", "רִבִּי", "מֵאִיר"]) else
  false

theorem textualCase  :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 26).take 5 = ["סְאָה", "לַגָּמָל", "שְׁלֹשָׁה", "קַבִּין", "לַחֲמוֹר."]) ∧
    (allowanceKav true = 6 ∧ allowanceKav false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 15).take 6 = ["וְכַמָּה", "יוֹסִיף", "עַל", "מַשָּׂאוֹ", "וִיהֵא", "חַיָיב."]) ∧
    (liableForExtra false 3 = true ∧ liableForExtra false 2 = false ∧ liableForExtra true 6 = true ∧ liableForExtra true 5 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SeahForACamelThreeKavForADonkey
