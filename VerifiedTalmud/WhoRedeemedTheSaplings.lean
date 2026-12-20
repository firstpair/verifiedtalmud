import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 29b:9. Keep Avin and Yitzḥak as the speakers. Yirmeya is dozing when they discuss bar Padda’s ruling, and bar Padda is cited. All four roles have separate entries. The question continues on Nedarim 30a. In his reply Yirmeya distinguishes redemption by the owner from redemption by another and puts the proposed analogy in the latter class. Test only the effect of changing the redeemer. -/
namespace Talmud.WhoRedeemedTheSaplings
open Catalog

def words : List String := ["יתיב", "רבי", "אבין", "ורב", "יצחק", "ברבי", "קמיה", "דרבי", "ירמיה", "וקא", "מנמנם", "רבי", "ירמיה", "יתבי", "וקאמרי", "לבר", "פדא", "דאמר", "פדאן", "חוזרות", "וקודשות"]
def context30ap1 : List String := ["תפשוט", "דבעי", "רב", "הושעיא", "הנותן", "שתי", "פרוטות", "לאשה", "ואמר", "לה", "באחת", "התקדשי", "לי", "היום", "ובאחת", "התקדשי", "לי", "לאחר", "שאגרשיך", "הכי", "נמי", "דהוו", "קידושי"]
def context30ap2 : List String := ["איתער", "בהו", "רבי", "ירמיה", "אמר", "להו", "מאי", "קא", "מדמיתון", "פדאן", "הוא", "לפדאום", "אחרים", "הכי", "אמר", "רבי", "יוחנן", "פדאן", "הוא", "חוזרות", "וקדושות", "פדאום", "אחרים", "אין", "חוזרות", "וקדושות", "ואשה", "כפדאוה", "אחרים", "דמיא"]


def renewed (redeemer owner : Person) := decide (redeemer = owner)
def speakers := [«rabbi-avin-unspecified»,«rav-yitzhak-son-of-rabbi-nedarim»]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-unspecified» then decide ((words.drop 1).take 2 = ["רבי", "אבין"]) else
  if p = «rav-yitzhak-son-of-rabbi-nedarim» then decide ((words.drop 3).take 3 = ["ורב", "יצחק", "ברבי"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 6).take 3 = ["קמיה", "דרבי", "ירמיה"]) else
  if p = «bar-padda» then decide ((words.drop 15).take 2 = ["לבר", "פדא"]) else
  false

theorem firstExchange :
    (inPassage «rabbi-avin-unspecified» = true ∧
     inPassage «rav-yitzhak-son-of-rabbi-nedarim» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «bar-padda» = true ∧
     (words.drop 0).take 13 = ["יתיב", "רבי", "אבין", "ורב", "יצחק", "ברבי", "קמיה", "דרבי", "ירמיה", "וקא", "מנמנם", "רבי", "ירמיה"] ∧
     (words.drop 15).take 6 = ["לבר", "פדא", "דאמר", "פדאן", "חוזרות", "וקודשות"]) ∧
    ((speakers ++ [«rabbi-yirmeyah»,«bar-padda»]).Nodup ∧ speakers.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem changeOfRedeemer (a b : Person) :
    (inPassage «rabbi-yirmeyah» = true ∧
     inPassage «bar-padda» = true ∧
     (context30ap1.drop 10).take 9 = ["באחת", "התקדשי", "לי", "היום", "ובאחת", "התקדשי", "לי", "לאחר", "שאגרשיך"] ∧
     (context30ap2.drop 17).take 9 = ["פדאן", "הוא", "חוזרות", "וקדושות", "פדאום", "אחרים", "אין", "חוזרות", "וקדושות"] ∧
     (context30ap2.drop 26).take 4 = ["ואשה", "כפדאוה", "אחרים", "דמיא"] ∧
     (words.drop 15).take 6 = ["לבר", "פדא", "דאמר", "פדאן", "חוזרות", "וקודשות"]) ∧
    (renewed a a ≠ renewed b a ↔ b ≠ a) := by
  refine ⟨by decide, ?_⟩
  by_cases h : b = a <;> simp [renewed,h]

end Talmud.WhoRedeemedTheSaplings
