import VerifiedTalmud.Catalog
/-! 7:2:2. There one may not keep eating on the strength of what remains on the plant, because those shoots never harden. The first flag marks what remains on the plant, the second that it hardens. Here the growth eventually hardens and becomes like the parent plant, so eating continues on its strength. -/
namespace Talmud.ShootsThatHardenLikeTheParent
open Catalog

def words : List String := ["הלכה:", "בְּרֹאשָׁה", "דְפִירְקָא", "אַתְּ", "אָמַר", "אֵין", "אוֹכְלִין", "עַל", "הָעִיקָּר.", "וָכָא", "אַתְּ", "אָמַר", "אוֹכְלִין", "עַל", "הָעִיקָּר.", "אָמַר", "רִבִּי", "פִּינְחָס", "תַּמָּן", "אֵין", "סוֹפָן", "לְהַקְשׁוֹת.", "בְּרַם", "הָכָא", "סוֹפוֹ", "לְהַקְשׁוֹת", "מִכֵּיוָן", "שֶׁהֻקְּשׁוּ", "נַעֲשֹוּ", "כָאָבִיהֶן."]

abbrev mayEatOnStock (stockRemains hardens : Bool) : Bool := stockRemains && hardens

def inPassage (p : Person) : Bool :=
  if p = «rabbi-pinchas» then decide ((words.drop 17).take 1 = ["פִּינְחָס"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 3).take 5 = ["אַתְּ", "אָמַר", "אֵין", "אוֹכְלִין", "עַל"]) ∧
    (mayEatOnStock true false = false ∧ mayEatOnStock false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-pinchas» = true ∧
     (words.drop 24).take 2 = ["סוֹפוֹ", "לְהַקְשׁוֹת"]) ∧
    (mayEatOnStock true true = true ∧ mayEatOnStock false h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ShootsThatHardenLikeTheParent
