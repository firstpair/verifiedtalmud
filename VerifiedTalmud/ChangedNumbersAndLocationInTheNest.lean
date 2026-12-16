import VerifiedTalmud.Catalog
/-! 1:5:1. The two opposite color changes both fail. In the two count examples with matching color, losing one bird fits the original group but finding an extra bird does not. Restrict the comparison to those two counts. The birds were designated inside. With other tests passed, finding them outside blocks use precisely if other birds could account for the find. -/
namespace Talmud.ChangedNumbersAndLocationInTheNest
open Catalog

def words : List String := ["משנה:", "זִימֵּן", "שְׁחוֹרִים", "וּמָצָא", "לְבָנִים", "לְבָנִים", "וּמָצָא", "שְׁחוֹרִים", "שְׁנַיִם", "וּמָצָא", "שְׁלֹשָׁה", "אֲסוּרִין.", "שְׁלֹשָׁה", "וּמָצָא", "שְׁנַיִם", "מוּתָּרִין.", "בְּתוֹךְ", "הַקֵּן", "וּמָצָא", "לִפְנֵי", "הַקֵּן", "אֲסוּרִין.", "וְאִם", "אֵין", "שָׁם", "אֶלָּא", "הֵם", "הֲרֵי", "אֵלּוּ", "מוּתָּרִין:"]

abbrev count1009 (expected found : Nat) := found ≤ expected
abbrev place1009 (outside others : Bool) := !(outside && others)

theorem textualCase  :
    ((words.drop 1).take 11 = ["זִימֵּן", "שְׁחוֹרִים", "וּמָצָא", "לְבָנִים", "לְבָנִים", "וּמָצָא", "שְׁחוֹרִים", "שְׁנַיִם", "וּמָצָא", "שְׁלֹשָׁה", "אֲסוּרִין."] ∧
     (words.drop 12).take 4 = ["שְׁלֹשָׁה", "וּמָצָא", "שְׁנַיִם", "מוּתָּרִין."]) ∧
    ((false == true) = (true == false) ∧ ¬ count1009 2 3 ∧ count1009 3 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (out others : Bool) :
    ((words.drop 16).take 6 = ["בְּתוֹךְ", "הַקֵּן", "וּמָצָא", "לִפְנֵי", "הַקֵּן", "אֲסוּרִין."] ∧
     (words.drop 22).take 8 = ["וְאִם", "אֵין", "שָׁם", "אֶלָּא", "הֵם", "הֲרֵי", "אֵלּוּ", "מוּתָּרִין:"]) ∧
    (place1009 out others = false ↔ out = true ∧ others = true) := by
  refine ⟨by decide, ?_⟩
  cases out <;> cases others <;> decide

end Talmud.ChangedNumbersAndLocationInTheNest
