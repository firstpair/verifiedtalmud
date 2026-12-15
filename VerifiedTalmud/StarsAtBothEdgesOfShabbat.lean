import VerifiedTalmud.Catalog
/-! 1:1:7. Encode exemption, a suspended guilt offering and a sin offering as zero, one and two. Restrict the domain to the three reported observations. Reverse the order of the three counts to compare the two tables. -/
namespace Talmud.StarsAtBothEdgesOfShabbat
open Catalog

def words : List String := ["בְּעֶרֶב", "שַׁבָּת", "רָאָה", "כוֹכָב", "אֶחָד", "וְעָשָׂה", "מְלָאכָה", "פָּטוּר.", "שְׁנַיִם", "מֵבִיא", "אָשָׁם", "תָּלוּי.", "שְׁלֹשָׁה", "מֵבִיא", "חַטָּאת.", "בְּמוֹצָאֵי", "שַׁבָּת", "רָאָה", "כוֹכָב", "אֶחָד", "וְעָשָׂה", "מְלָאכָה", "מֵבִיא", "חַטָּאת.", "שְׁנַיִם", "מֵבִיא", "אָשָׁם", "תָּלוּי.", "שְׁלֹשָׁה", "פָּטוּר."]

abbrev level (entering : Bool) (stars : Nat) := if entering then stars - 1 else 3 - stars

theorem textualCase (n : Nat) :
    ((words.drop 0).take 15 = ["בְּעֶרֶב", "שַׁבָּת", "רָאָה", "כוֹכָב", "אֶחָד", "וְעָשָׂה", "מְלָאכָה", "פָּטוּר.", "שְׁנַיִם", "מֵבִיא", "אָשָׁם", "תָּלוּי.", "שְׁלֹשָׁה", "מֵבִיא", "חַטָּאת."] ∧
     (words.drop 15).take 15 = ["בְּמוֹצָאֵי", "שַׁבָּת", "רָאָה", "כוֹכָב", "אֶחָד", "וְעָשָׂה", "מְלָאכָה", "מֵבִיא", "חַטָּאת.", "שְׁנַיִם", "מֵבִיא", "אָשָׁם", "תָּלוּי.", "שְׁלֹשָׁה", "פָּטוּר."]) ∧
    (1 ≤ n → n ≤ 3 → (level true n = level false n ↔ n = 2)) := by
  refine ⟨by decide, ?_⟩
  change 1 ≤ n → n ≤ 3 → (n - 1 = 3 - n ↔ n = 2); omega

theorem consequence (n : Nat) :
    ((words.drop 15).take 15 = ["בְּמוֹצָאֵי", "שַׁבָּת", "רָאָה", "כוֹכָב", "אֶחָד", "וְעָשָׂה", "מְלָאכָה", "מֵבִיא", "חַטָּאת.", "שְׁנַיִם", "מֵבִיא", "אָשָׁם", "תָּלוּי.", "שְׁלֹשָׁה", "פָּטוּר."]) ∧
    (1 ≤ n → n ≤ 3 → level false n = level true (4-n)) := by
  refine ⟨by decide, ?_⟩
  change 1 ≤ n → n ≤ 3 → 3 - n = 4 - n - 1; omega

end Talmud.StarsAtBothEdgesOfShabbat
