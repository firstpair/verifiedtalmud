import VerifiedTalmud.Catalog
/-! 3:5:8. Apply the one-partner trigger symmetrically to each of the four pairs. Compare it with a policy checking the first partner alone. Follow the bracketed reading for the workers. In a case requiring closure, both privacy and a different location are required for their activity. -/
namespace Talmud.SharedShopDuringMourning
open Catalog

def words : List String := ["שְׁנֵי", "אַחִין", "שְׁנֵי", "שׁוּתָפִין", "שְׁנֵי", "טַבָּחִים", "שְׁנֵי", "חֶנְוָונִים", "שֶׁאִירַע", "לְאֲחָד", "מֵהֶן", "דָּבָר", "הֲרֵי", "אֵילּוּ", "נוֹעֲלִין", "אֶת", "חָנוּתָן.", "(וַחֲבֵירָיו", "וּפוֹעֲלִין)", "[וַחַמָּרָיו", "וּפוֹעֲלָיו]", "עוֹשִׂין", "בְּצִינְעָה", "בְמָקוֹם", "אַחֵר."]

abbrev shut1799 (left right : Bool) := left || right
abbrev work1799 (privateWork elsewhere : Bool) := privateWork && elsewhere

theorem textualCase (a b : Bool) :
    ((words.drop 0).take 17 = ["שְׁנֵי", "אַחִין", "שְׁנֵי", "שׁוּתָפִין", "שְׁנֵי", "טַבָּחִים", "שְׁנֵי", "חֶנְוָונִים", "שֶׁאִירַע", "לְאֲחָד", "מֵהֶן", "דָּבָר", "הֲרֵי", "אֵילּוּ", "נוֹעֲלִין", "אֶת", "חָנוּתָן."]) ∧
    (shut1799 a b ≠ a ↔ a = false ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (p e : Bool) :
    ((words.drop 12).take 5 = ["הֲרֵי", "אֵילּוּ", "נוֹעֲלִין", "אֶת", "חָנוּתָן."] ∧
     (words.drop 19).take 6 = ["[וַחַמָּרָיו", "וּפוֹעֲלָיו]", "עוֹשִׂין", "בְּצִינְעָה", "בְמָקוֹם", "אַחֵר."]) ∧
    ((shut1799 true false = true ∧ work1799 p e = true) ↔ p = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases e <;> decide

end Talmud.SharedShopDuringMourning
