import VerifiedTalmud.Catalog
/-! 5b:27–29. The first flag marks a donkey, the second Rabbi Yosei HaGelili’s reading of the repeated phrase. He reads “firstborn of a donkey” twice as excluding firstborn horses and camels from the redemption of an impure animal. The first flag marks a donkey, the second redemption with any item. The baraita still entertains the reading that donkeys are redeemed with a lamb while horses and camels are redeemed with anything; the model states that reading, which the baraita goes on to reject. -/
namespace Talmud.DonkeyFirstbornNotHorsesOrCamels
open Catalog

def paragraph27 : List String := ["ורבי", "יוסי", "הגלילי", "האי", "פטר", "חמור", "פטר", "חמור", "מאי", "עביד", "ליה"]
def paragraph28 : List String := ["מיבעי", "ליה", "לכדתניא", "ר'", "יוסי", "הגלילי", "אומר", "מתוך", "שנא'", "(במדבר", "יח,", "טו)", "אך", "פדה", "תפדה", "את", "בכור", "האדם", "ואת", "בכור", "הבהמה", "הטמאה", "תפדה", "שומע", "אני", "אפי'", "פטרי", "סוסים", "וגמלים", "ת\"ל", "פטר", "חמור", "פטר", "חמור", "אמרתי", "לך", "ולא", "פטרי", "סוסים", "וגמלים"]
def paragraph29 : List String := ["ועדיין", "אני", "אומר", "פטרי", "חמור", "בשה", "פטרי", "סוסים", "וגמלים", "בכל", "דבר"]

def words : List String := paragraph27 ++ paragraph28 ++ paragraph29
abbrev mustRedeem (donkey yoseiReading : Bool) := donkey || !yoseiReading
abbrev redeemedWithLamb (donkey anything : Bool) := if donkey then !anything else anything

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-hagelili» then decide ((words.drop 1).take 2 = ["יוסי", "הגלילי"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 41).take 10 = ["פטר", "חמור", "פטר", "חמור", "אמרתי", "לך", "ולא", "פטרי", "סוסים", "וגמלים"]) ∧
    (mustRedeem false true = false ∧ mustRedeem true y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-hagelili» = true ∧
     (words.drop 54).take 8 = ["פטרי", "חמור", "בשה", "פטרי", "סוסים", "וגמלים", "בכל", "דבר"]) ∧
    (redeemedWithLamb true false = true ∧ redeemedWithLamb true true = false ∧ redeemedWithLamb false true = true ∧ redeemedWithLamb false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DonkeyFirstbornNotHorsesOrCamels
