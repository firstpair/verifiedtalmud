import VerifiedTalmud.Catalog
/-! 14:2:3. When each of two categories appears once among the husbands and once among the wives, matching status is the same for both couples. Exactly one matched couple is impossible. Swapping either pair of positions changes the classification, while swapping both preserves it. Thus the two arrangements can differ despite identical counts of the individuals in each category. -/
namespace Talmud.YohananAndTheCrossedPairings
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "לֵית", "כֵּן", "עַל", "רֹאשָׁהּ.", "אִית", "כֵּן", "עַל", "סוֹפָהּ.", "מַה", "אִית", "כֵּן", "עַל", "רֹאשָׁהּ.", "כְּשֶׁהָיָה", "חֵרֵשׁ", "בַּעַל", "הַחֵרֶשֶׁת", "פִּיקֵּחַ", "בַּעַל", "הַפִּקַּחַת.", "אֲבָל", "אִם", "הָיָה", "חֵרֵשׁ", "בַּעַל", "הַפִּיקַּחַת", "פִּיקֵּחַ", "בַּעַל", "חֵרֶשֶׁת", "הָדָא", "הִיא", "דְתַנִּינָן", "דְּבָתָר", "דְּבָתָר", "דְּבַתְרָה."]

def sameKind (x y : Bool) := x == y

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 7 = ["כְּשֶׁהָיָה", "חֵרֵשׁ", "בַּעַל", "הַחֵרֶשֶׁת", "פִּיקֵּחַ", "בַּעַל", "הַפִּקַּחַת."] ∧
     (words.drop 23).take 9 = ["אֲבָל", "אִם", "הָיָה", "חֵרֵשׁ", "בַּעַל", "הַפִּיקַּחַת", "פִּיקֵּחַ", "בַּעַל", "חֵרֶשֶׁת"]) ∧
    (sameKind h w = sameKind (!h) (!w)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence (h w x y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 4 = ["לֵית", "כֵּן", "עַל", "רֹאשָׁהּ."] ∧
     (words.drop 7).take 4 = ["אִית", "כֵּן", "עַל", "סוֹפָהּ."] ∧
     (words.drop 23).take 9 = ["אֲבָל", "אִם", "הָיָה", "חֵרֵשׁ", "בַּעַל", "הַפִּיקַּחַת", "פִּיקֵּחַ", "בַּעַל", "חֵרֶשֶׁת"]) ∧
    (sameKind (h != x) (w != y) ≠ sameKind h w ↔ x ≠ y) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> cases x <;> cases y <;> decide

end Talmud.YohananAndTheCrossedPairings
