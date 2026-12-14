import VerifiedTalmud.Catalog
/-! 45a:6–8. The first flag is Beit Hillel’s view, the second fruit redeemed onto coins, the third the view that the dispute covers fruit as well. Beit Shammai hold that silver means only the first silver. On the first view all agree that fruit may be redeemed onto dinars; on the other, there too Beit Shammai disagree. Rabbi Yoḥanan and Reish Lakish hold these views, it is not said which. -/
namespace Talmud.DinarsForSelaimSecondTithe
open Catalog

def paragraph6 : List String := ["לישנא", "אחרינא", "אמרי", "לה", "רבי", "יוחנן", "וריש", "לקיש", "חד", "אמר", "מחלוקת", "בסלעין", "על", "דינרים", "דב\"ש", "סברי", "הכסף", "כסף", "ראשון", "ולא", "כסף", "שני"]
def paragraph7 : List String := ["וב\"ה", "סברי", "הכסף", "כסף", "ריבה", "ואפילו", "כסף", "שני", "אבל", "פירות", "על", "דינרין", "דברי", "הכל", "מחללינן", "דאכתי", "כסף", "ראשון", "הוא"]
def paragraph8 : List String := ["וחד", "אמר", "אף", "בפירות", "על", "דינרין", "נמי", "מחלוקת"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev mayExchange (hillel fruitForCoin : Bool) (disputeIncludesFruit : Bool) : Bool := hillel || (fruitForCoin && !disputeIncludesFruit)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["רבי", "יוחנן", "וריש"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (f d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 6 = ["הכסף", "כסף", "ראשון", "ולא", "כסף", "שני"]) ∧
    (mayExchange false false d = false ∧ mayExchange true f d = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases d <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 8 = ["וחד", "אמר", "אף", "בפירות", "על", "דינרין", "נמי", "מחלוקת"]) ∧
    (mayExchange false true false = true ∧ mayExchange false true true = false ∧ mayExchange true true x = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.DinarsForSelaimSecondTithe
