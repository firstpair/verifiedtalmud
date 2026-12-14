import VerifiedTalmud.Catalog
/-! 3:8:9–10. For other relatives the limit is thirty days. For a parent no day is fixed, and he returns when his companions rebuke him. Thirty days are counted as one month. -/
namespace Talmud.MournerTradeAndFeasts
open Catalog

def paragraph9 : List String := ["עַל", "כָּל", "הַמֵּתִים", "הוּא", "אָסוּר", "לֵילֵךְ", "בִּסְּחוֹרָה", "עַד", "שְׁלֹשִׁים", "יוֹם.", "עַל", "אָבִיו", "וְעַל", "אִמּוֹ", "עַד", "שֶׁיִּגְעֲרוּ", "בוֹ", "חֲבֵירָיו", "וְיֹאמְרוּ", "לוֹ.", "צֵא", "עִמָּנוּ."]
def paragraph10 : List String := ["עַל", "כָּל", "הַמֵּתִים", "הוּא", "אָסוּר", "לֵילֵךְ", "בִּסְּעוּדָה", "עַד", "שְׁלֹשִים", "יוֹם.", "עַל", "אָבִיו", "וְעַל", "אִמּוֹ", "עַד", "שְׁנֵים", "עָשָׂר", "חוֹדֶשׁ.", "אִם", "הָיְתָה", "חֲבוּרַת", "מִצְוָה", "אוֹ", "קִידּוּשׁ", "הַחוֹדֶשׁ", "<מוּתָּר>."]

def words : List String := paragraph9 ++ paragraph10
abbrev tradeAllowed (forParent : Bool) (day : Nat) (rebuked : Bool) : Bool := if forParent then rebuked else day > 30
abbrev feastMonths (forParent : Bool) : Nat := if forParent then 12 else 1

theorem textualCase (r : Bool) :
    ((words.drop 14).take 5 = ["עַד", "שֶׁיִּגְעֲרוּ", "בוֹ", "חֲבֵירָיו", "וְיֹאמְרוּ"]) ∧
    (tradeAllowed false 31 r = true ∧ tradeAllowed false 30 r = false ∧ (tradeAllowed true 30 r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 36).take 3 = ["עַד", "שְׁנֵים", "עָשָׂר"]) ∧
    (feastMonths true = 12 ∧ feastMonths true = 12 * feastMonths false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MournerTradeAndFeasts
