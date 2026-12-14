import VerifiedTalmud.Catalog
/-! 33a:19–21. The first flag marks a house in unwalled courtyards, the second a Jubilee that arrives in the second year after the sale; a walled-city house would pass to the buyer and a field would need the full years, so the verse is needed. The first flag marks redemption by another from the Temple treasury, the second the arrival of the Jubilee before the owner redeemed it; then it returns to the owner. The baraita supports Rav Huna and refutes Rabbi Oshaya. -/
namespace Talmud.CourtyardHouseConsecratedAndRedeemed
open Catalog

def paragraph19 : List String := ["וביובל", "יצא", "למה", "לי", "אמר", "רב", "פפא", "לא", "נצרכא", "אלא", "למוכר", "בית", "בבתי", "החצרים", "ופגע", "בו", "יובל", "בשנה", "שניה"]
def paragraph20 : List String := ["למאי", "מדמית", "ליה", "אי", "לבתי", "ערי", "חומה", "מדמית", "ליה", "איחלט", "ליה", "ללוקח", "אי", "לשדה", "אחוזה", "מדמית", "ליה", "השלמה", "בעי", "להכי", "אצטריך", "וביובל", "יצא"]
def paragraph21 : List String := ["תניא", "כוותיה", "דרב", "הונא", "ותיובתא", "דרבי", "אושעיא", "המקדיש", "בית", "בבתי", "החצרים", "הרי", "זה", "גואל", "מיד", "וגואלו", "לעולם", "גאלו", "אחר", "מיד", "הקדש", "הגיע", "יובל", "ולא", "נגאל", "חוזר", "לבעלים", "ביובל"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev needsVerse (courtyardHouse jubileeInSecondYear : Bool) := courtyardHouse && jubileeInSecondYear
abbrev returnsToOwner (redeemedByOther jubileeArrived : Bool) := redeemedByOther && jubileeArrived

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 4).take 3 = ["אמר", "רב", "פפא"]) else
  if p = «rav-huna» then decide ((words.drop 44).take 2 = ["דרב", "הונא"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 47).take 2 = ["דרבי", "אושעיא"]) else
  false

theorem textualCase (j c : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 10).take 9 = ["למוכר", "בית", "בבתי", "החצרים", "ופגע", "בו", "יובל", "בשנה", "שניה"]) ∧
    (needsVerse true true = true ∧ needsVerse false j = false ∧ needsVerse c false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases c <;> decide

theorem consequence (j r : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 59).take 10 = ["גאלו", "אחר", "מיד", "הקדש", "הגיע", "יובל", "ולא", "נגאל", "חוזר", "לבעלים"]) ∧
    (returnsToOwner true true = true ∧ returnsToOwner false j = false ∧ returnsToOwner r false = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases r <;> decide

end Talmud.CourtyardHouseConsecratedAndRedeemed
