import VerifiedTalmud.Catalog
/-! 7:10:3. After two mornings, of the fourteenth and the fifteenth: on the sixteenth. On the third day, the same interval of two mornings counted from the first day. -/
namespace Talmud.PesachLeftoversAfterTwoMornings
open Catalog

def words : List String := ["מַה", "חֲמִית", "מֵימַר.", "וְלֹא", "תוֹתִירוּ", "מִמֶּנּוּ", "עַד", "בּוֹקֶר", "וְהַנּוֹתָר", "מִמֶּנּוּ", "עַד", "בּוֹקֶר", "בָּאֵשׁ", "תִּשְׂרוֹפוּ.", "אַחַר", "שְׁנֵי", "בְקָרִים", "אַחַר", "בּוֹקְרוֹ", "שֶׁלְאַרְבָּעָה", "עָשָׂר", "וְאַחַר", "בּוֹקְרוֹ", "שֶׁלַחֲמִשָּׁה", "עָשָׂר.", "וְכָתוּב", "וְהַנּוֹתָר", "מִבְּשַׂר", "הַזָּבַח", "בַּיּוֹם", "הַשְּׁלִישִׁי", "בָּאֵשׁ", "יִשָּׂרֵף."]

abbrev burnDay (startDay mornings : Nat) : Nat := startDay + mornings

theorem textualCase  :
    ((words.drop 14).take 3 = ["אַחַר", "שְׁנֵי", "בְקָרִים"]) ∧
    (burnDay 14 2 = 16) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 3 = ["בַּיּוֹם", "הַשְּׁלִישִׁי", "בָּאֵשׁ"]) ∧
    (burnDay 1 2 = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PesachLeftoversAfterTwoMornings
