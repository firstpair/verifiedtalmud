import VerifiedTalmud.Catalog
/-! 4a:11–12. The first flag says the house is presumed searched, the second that the lessor is at hand to be asked. Where he can be asked one asks him; the question matters when he is absent, whether the lessee must trouble himself to search. With the presumption he need not. Rav Naḥman bar Yitzḥak cites the baraita that everyone is believed about removing leaven, even three classes not normally believed: women, slaves and minors. From this he infers the presumption that the house was searched. -/
namespace Talmud.IsALetHousePresumedSearched
open Catalog

def paragraph11 : List String := ["בעו", "מיניה", "מרב", "נחמן", "בר", "יצחק", "המשכיר", "בית", "לחברו", "בארבעה", "עשר", "חזקתו", "בדוק", "או", "אין", "חזקתו", "בדוק", "למאי", "נ\"מ", "לישייליה", "דליתיה", "להאי", "דלשיוליה", "לאטרוחי", "להאי", "מאי"]
def paragraph12 : List String := ["אמר", "להו", "רב", "נחמן", "בר", "יצחק", "תניתוה", "הכל", "נאמנים", "על", "ביעור", "חמץ", "אפילו", "נשים", "אפילו", "עבדים", "אפילו", "קטנים", "מאי", "טעמא", "מהימני"]

def words : List String := paragraph11 ++ paragraph12
abbrev believed : List String := ["women", "slaves", "minors"]
abbrev lesseeMustSearch (presumedSearched lessorAvailable : Bool) : Bool := !presumedSearched && !lessorAvailable

def inPassage (p : Person) : Bool :=
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 26).take 6 = ["אמר", "להו", "רב", "נחמן", "בר", "יצחק"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 19).take 5 = ["לישייליה", "דליתיה", "להאי", "דלשיוליה", "לאטרוחי"]) ∧
    (lesseeMustSearch true a = false ∧ lesseeMustSearch false false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 38).take 6 = ["אפילו", "נשים", "אפילו", "עבדים", "אפילו", "קטנים"]) ∧
    (believed.length = 3 ∧ "minors" ∈ believed) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IsALetHousePresumedSearched
