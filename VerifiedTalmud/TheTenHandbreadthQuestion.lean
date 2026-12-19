import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 4b:14. For the teaching reported on 4b:15–17 take a nine-handbreadth Ark and one-handbreadth cover. Test height alone, taking the proposed separation of domains as the premise. The variant substitutes Rabbi Yonatan for Rabbi Yoḥanan in the second pair of teachers. The same proposed measurement in either report yields the same least sufficient cover thickness over nine. -/
namespace Talmud.TheTenHandbreadthQuestion
open Catalog

def words : List String := ["ושאינה", "גבוהה", "עשרה", "טפחים:", "מנלן"]

def context4bp15 : List String := ["אתמר", "רב", "ורבי", "חנינא", "ורבי", "יוחנן", "ורב", "חביבא", "מתנו"]
def context4bp16 : List String := ["בכולה", "סדר", "מועד", "כל", "כי", "האי", "זוגא", "חלופי", "רבי", "יוחנן", "ומעיילי", "רבי", "יונתן"]
def context4bp17 : List String := ["ארון", "תשעה", "וכפורת", "טפח", "הרי", "כאן", "עשרה", "וכתיב", "(שמות", "כה,", "כב)", "ונועדתי", "לך", "שם", "ודברתי", "אתך", "מעל", "הכפורת"]
def enough (h : Nat) := 10 ≤ h
def reaches (h cover : Nat) := 9+cover ≤ h
def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context4bp15.drop 1).take 1 = ["רב"]) else
  if p = «rabbi-chanina-b-chama» then decide ((context4bp15.drop 2).take 2 = ["ורבי", "חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context4bp15.drop 4).take 2 = ["ורבי", "יוחנן"]) else
  if p = «rav-haviva» then decide ((context4bp15.drop 6).take 2 = ["ורב", "חביבא"]) else
  if p = «rabbi-yonatan-moed-variant» then decide ((context4bp16.drop 11).take 2 = ["רבי", "יונתן"]) else
  false

theorem textualCase (h : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 0).take 4 = ["ושאינה", "גבוהה", "עשרה", "טפחים:"] ∧
     (words.drop 4).take 1 = ["מנלן"]) ∧
    (((context4bp17.drop 0).take 7 = ["ארון", "תשעה", "וכפורת", "טפח", "הרי", "כאן", "עשרה"]) ∧ ((reaches h 1 ↔ enough h) ∧ ¬ enough 9 ∧ enough 10)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold reaches enough
  omega

theorem consequence (t : Nat) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yonatan-moed-variant» = true ∧
     inPassage «rav-haviva» = true ∧
     (words.drop 2).take 2 = ["עשרה", "טפחים:"] ∧
     (words.drop 4).take 1 = ["מנלן"]) ∧
    (((context4bp17.drop 0).take 7 = ["ארון", "תשעה", "וכפורת", "טפח", "הרי", "כאן", "עשרה"]) ∧ ((enough (9+t) ↔ 1 ≤ t) ∧ (9+t = 10 ↔ t = 1))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold enough
  omega

end Talmud.TheTenHandbreadthQuestion
