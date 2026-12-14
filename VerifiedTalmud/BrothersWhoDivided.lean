import VerifiedTalmud.Catalog
/-! 52b:12–14. Rabbi Asi in the name of Rabbi Yoḥanan treats them as purchasers. Rav Hoshaya objects from the list of things that do not return. The reading is given in the name of Rabbi Elazar ben Shammua: “return” means the division is void. Rav Sheshet had asked whether this was meant. -/
namespace Talmud.BrothersWhoDivided
open Catalog

def paragraph12 : List String := ["אמר", "רבי", "אסי", "אמר", "רבי", "יוחנן", "האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל", "מותיב", "רב", "הושעיא", "ואלו", "שאין", "חוזרין", "ביובל", "הבכורה"]
def paragraph13 : List String := ["אמר", "ליה", "ר'", "אלעזר", "מאי", "אין", "חוזרין", "אין", "חוזרין", "לבטלה", "מתקיף", "לה", "רב", "ששת", "מכלל", "דמאן", "דאמר", "חוזרין", "חוזרין", "לבטלה", "קאמר"]
def paragraph14 : List String := ["קרי", "רב", "חמא", "עליה", "דרב", "ששת", "(קהלת", "ז,", "יא)", "טובה", "חכמה", "עם", "נחלה", "ולא", "שמיע", "(להו)", "הא", "דכי", "אתי", "רבין", "אמר", "רבי", "יוחנן", "ואמרי", "לה", "ר'", "אלעזר", "אמר", "משום", "רבי", "אלעזר", "בן", "שמוע", "מאי", "חוזרין", "חוזרין", "לבטלה:"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev returns (purchasers jubilee : Bool) := purchasers && jubilee
abbrev divisionStands (returnMeansVoid : Bool) := !returnMeansVoid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-assi» then decide ((words.drop 1).take 2 = ["רבי", "אסי"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["רבי", "יוחנן", "האחין"]) else
  if p = «rav-hoshaya» then decide ((words.drop 15).take 2 = ["רב", "הושעיא"]) else
  if p = «rav-sheshet» then decide ((words.drop 34).take 2 = ["רב", "ששת"]) else
  if p = «ravina-(i)» then decide ((words.drop 62).take 1 = ["רבין"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 72).take 4 = ["רבי", "אלעזר", "בן", "שמוע"]) else
  false

theorem textualCase (j : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 6).take 8 = ["האחין", "שחלקו", "לקוחות", "הן", "ומחזירין", "זה", "לזה", "ביובל"]) ∧
    (returns true j = true ↔ j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-assi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-hoshaya» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «ravina-(i)» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 76).take 4 = ["מאי", "חוזרין", "חוזרין", "לבטלה:"]) ∧
    (divisionStands v = false ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.BrothersWhoDivided
