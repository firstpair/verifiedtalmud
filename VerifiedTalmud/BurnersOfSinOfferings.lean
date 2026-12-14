import VerifiedTalmud.Catalog
/-! 83a:11–12. The first flag marks the Yom Kippur offerings, the second a scriptural source for the others. The repeated word sin offering supplies it, so whoever burns any burned sin offering defiles his garments. Word 1 is the repeated sin offering, word 2 the phrase to atone. Rabbi Meir needs no repetition: to atone teaches it for every offering that atones. -/
namespace Talmud.BurnersOfSinOfferings
open Catalog

def paragraph11 : List String := ["לפי", "שלא", "למדנו", "אלא", "לפר", "ושעיר", "של", "יום", "הכפורים", "שנשרפין", "אבית", "הדשן", "מטמאין", "בגדים", "שאר", "נשרפין", "מנין", "ת\"ל", "חטאת", "חטאת", "דברי", "רבי", "יהודה"]
def paragraph12 : List String := ["רבי", "מאיר", "אומר", "אינו", "צריך", "הרי", "הוא", "אומר", "ואת", "פר", "החטאת", "ואת", "שעיר", "החטאת", "שאין", "תלמוד", "לומר", "לכפר", "מה", "תלמוד", "לומר", "לכפר", "לימד", "על", "כל", "המתכפרים", "שהשורפן", "מטמא", "בגדים"]

def words : List String := paragraph11 ++ paragraph12
abbrev defiles (yomKippur hasSource : Bool) : Bool := yomKippur || hasSource
abbrev sourceWord (meirView : Bool) : Nat := if meirView then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 20).take 3 = ["דברי", "רבי", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 23).take 4 = ["רבי", "מאיר", "אומר", "אינו"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 14).take 6 = ["שאר", "נשרפין", "מנין", "ת\"ל", "חטאת", "חטאת"]) ∧
    (defiles true s = true ∧ defiles false true = true ∧ defiles false false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 41).take 8 = ["מה", "תלמוד", "לומר", "לכפר", "לימד", "על", "כל", "המתכפרים"]) ∧
    (sourceWord true = 2 ∧ sourceWord false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BurnersOfSinOfferings
