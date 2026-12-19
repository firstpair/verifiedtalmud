import VerifiedTalmud.Catalog
/-! 69b:1–3. Path. Both. -/
namespace Talmud.GentileInShopOrBoat
open Catalog

def paragraph1 : List String := ["בבא", "להם", "דרך", "עקלתון", "אי", "הכי", "סיפא", "נמי", "כיון", "דאמר", "להם", "לכו", "ואני", "בא", "אחריכם", "סמכא", "דעתייהו:"]
def paragraph2 : List String := ["המניח", "עובד", "כוכבים", "בחנותו", "כו'", "המניח", "יינו", "בקרון", "או", "בספינה", "כו':", "וצריכא", "דאי", "תנא", "עובד", "כוכבים", "דסבר", "דלמא", "אתי", "וחזי", "ליה", "אבל", "בקרון", "או", "בספינה", "אימא", "דמפליג", "לה", "לספינתיה", "ועביד", "מאי", "דבעי"]
def paragraph3 : List String := ["ואי", "תנא", "בקרון", "או", "בספינה", "משום", "דסבר", "דלמא", "אתי", "באורחא", "אחריתי", "וקאי", "אגודא", "וחזי", "לי", "אבל", "עובד", "כוכבים", "בחנותו", "אימא", "אחיד", "לה", "לבבא", "ועביד", "כל", "דבעי", "קמ\"ל"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev needed5499 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["בבא", "להם", "דרך", "עקלתון"]) ∧
    (needed5499 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 1 = ["וצריכא"]) ∧
    (needed5499 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GentileInShopOrBoat
