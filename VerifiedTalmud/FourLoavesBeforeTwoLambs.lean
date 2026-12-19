import VerifiedTalmud.Catalog
/-! 47b:21. Separate the chosen pair from the remainder in the continuation. Both parts together account for every loaf without overlap. Rav Ḥisda permits an inside solution for Rabbi Yehuda HaNasi because non-sacred status arises there. When Ravina specifies redemption outside, Rav Ashi assigns that teaching to Rabbi Elazar son of Rabbi Shimon. Track the objection from removal after consecration alone. -/
namespace Talmud.FourLoavesBeforeTwoLambs
open Catalog

def words : List String := ["ת\"ר", "שחט", "שני", "כבשים", "על", "ארבע", "חלות", "מושך", "שתים", "מהן", "ומניפן"]

def context48ap1 : List String := ["והשאר", "נאכלות", "בפדיון", "אמרוה", "רבנן", "קמיה", "דרב", "חסדא", "הא", "דלא", "כרבי"]
def context48ap6 : List String := ["הא", "ודאי", "רבי", "אלעזר", "בר'", "שמעון", "היא", "דאי", "רבי", "הא", "איפסלו", "להו", "ביוצא"]
def context48ap5 : List String := ["אמר", "ליה", "רבינא", "לרב", "אשי", "והתניא", "כשהוא", "פודן", "אין", "פודן", "אלא", "בחוץ"]
def context48ap2 : List String := ["דאי", "רבי", "כיון", "דאמר", "שחיטה", "מקדשא", "דפריק", "להו", "היכא"]
def context48ap4 : List String := ["אמר", "להו", "רב", "חסדא", "לעולם", "כרבי", "ופריק", "להו", "גוואי", "וחולין", "ממילא", "קא", "הוויין"]
def compatible (slaughterConsecrates outsideOnly : Bool) := !(slaughterConsecrates && outsideOnly)
def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((context48ap1.drop 5).take 3 = ["קמיה", "דרב", "חסדא"]) else
  if p = «rabi» then decide ((context48ap1.drop 8).take 3 = ["הא", "דלא", "כרבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((context48ap6.drop 0).take 7 = ["הא", "ודאי", "רבי", "אלעזר", "בר'", "שמעון", "היא"]) else
  if p = «rav-ashi» then decide ((context48ap5.drop 3).take 2 = ["לרב", "אשי"]) else
  if p = «ravina-(i)» then decide ((context48ap5.drop 0).take 3 = ["אמר", "ליה", "רבינא"]) else
  false

theorem textualCase (waved rest : Nat) :
    ((words.drop 1).take 6 = ["שחט", "שני", "כבשים", "על", "ארבע", "חלות"] ∧
     (words.drop 7).take 4 = ["מושך", "שתים", "מהן", "ומניפן"]) ∧
    (((context48ap1.drop 0).take 3 = ["והשאר", "נאכלות", "בפדיון"]) ∧ (waved = 2 → waved + rest = 4 → rest = 2 ∧ waved = rest)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (outsideOnly : Bool) :
    (inPassage «rav-chisda» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 7).take 4 = ["מושך", "שתים", "מהן", "ומניפן"]) ∧
    (((context48ap1.drop 0).take 3 = ["והשאר", "נאכלות", "בפדיון"] ∧ (context48ap2.drop 2).take 4 = ["כיון", "דאמר", "שחיטה", "מקדשא"] ∧ (context48ap4.drop 6).take 7 = ["ופריק", "להו", "גוואי", "וחולין", "ממילא", "קא", "הוויין"] ∧ (context48ap5.drop 8).take 4 = ["אין", "פודן", "אלא", "בחוץ"] ∧ (context48ap6.drop 7).take 6 = ["דאי", "רבי", "הא", "איפסלו", "להו", "ביוצא"]) ∧ (compatible true outsideOnly ≠ compatible false outsideOnly ↔ outsideOnly = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases outsideOnly <;> decide

end Talmud.FourLoavesBeforeTwoLambs
