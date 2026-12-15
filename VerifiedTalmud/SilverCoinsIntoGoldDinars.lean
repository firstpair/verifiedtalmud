import VerifiedTalmud.Catalog
/-! 44b:10–11. View 0 is Beit Shammai, view 1 Beit Hillel; the flag marks exchanging currency into a commodity. Beit Shammai hold that silver is currency and gold a commodity, and currency is not redeemed onto a commodity. Rabbi Yoḥanan and Reish Lakish dispute the scope. The first flag marks a comparison with produce, the second with gold. Though silver is a commodity relative to gold, relative to produce it is currency. -/
namespace Talmud.SilverCoinsIntoGoldDinars
open Catalog

def paragraph10 : List String := ["תנן", "התם", "בית", "שמאי", "אומרים", "לא", "יעשה", "אדם", "סלעין", "דינרי", "זהב", "ובית", "הלל", "מתירין", "ר'", "יוחנן", "וריש", "לקיש", "חד", "אמר", "מחלוקת", "בסלעים", "על", "דינרין", "דב\"ש", "סברי", "כספא", "טבעא", "ודהבא", "פירא", "וטבעא", "אפירא", "לא", "מחללינן", "וב\"ה", "סברי", "כספא", "פירא", "ודהבא", "טבעא", "ופירא", "אטבעא", "מחללינן", "אבל", "פירות", "על", "דינרין", "דברי", "הכל", "מחללינן"]
def paragraph11 : List String := ["מ\"ט", "מידי", "דהוה", "אכסף", "לב\"ה", "כסף", "לב\"ה", "אע\"ג", "דכספא", "לגבי", "דהבא", "פירא", "הוי", "לגבי", "פירא", "טבעא", "הוי", "זהב", "נמי", "לב\"ש", "אע\"ג", "דדהבא", "לגבי", "כספא", "פירא", "הוי", "לגבי", "פירא", "טבעא", "הוי", "וחד", "אמר", "אף", "בפירות", "על", "דינרין", "מחלוקת"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayRedeem (currencyToCommodity : Bool) (view : Nat) : Bool := if view = 0 then !currencyToCommodity else true
abbrev silverIsCurrency (relativeToProduce relativeToGold : Bool) : Bool := relativeToProduce || !relativeToGold

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 14).take 2 = ["ר'", "יוחנן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 16).take 2 = ["וריש", "לקיש"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 30).take 4 = ["וטבעא", "אפירא", "לא", "מחללינן"]) ∧
    (mayRedeem true 0 = false ∧ mayRedeem c 1 = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 63).take 4 = ["לגבי", "פירא", "טבעא", "הוי"]) ∧
    (silverIsCurrency true g = true ∧ silverIsCurrency false true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.SilverCoinsIntoGoldDinars
