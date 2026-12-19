import VerifiedTalmud.Catalog
/-! 99a:1–2, 99a:3–4, 99a:7, 99a:11. Use Rav Huna son of Rav Natan’s discount reading. Compare a property worth 101 against a remaining entitlement of 100 and one worth 100 against the same balance. Charge value against the widow’s own balance independently at each sale. With 400 initially, even a sale worth 200 for 100 can still fit the first balance. If he still needs the other half, separate conveyances replace a single deed with two. This is the proposed objection. A coat worth six bought for three can fulfill the request. Spending the remaining three on a cloak is a separate use of consecrated funds. -/
namespace Talmud.SalesInStagesAndCloth
open Catalog

def paragraph1 : List String := ["הא", "מדסיפא", "בדאוזיל", "הוי", "רישא", "בדלא", "אוזיל", "דקתני", "סיפא", "היתה", "כתובתה", "ארבע", "מאות", "זוז", "מכרה", "לזה", "במנה", "ולזה", "במנה", "ולאחרון", "יפה", "מנה", "ודינר", "במנה", "של", "אחרון", "מכרה", "בטל", "ושל", "כולן", "מכרן", "קיים"]
def paragraph2 : List String := ["לא", "רישא", "וסיפא", "בדאוזיל", "וסיפא", "הא", "קא", "משמע", "לן", "טעמא", "דאוזיל", "בדיתמי", "אבל", "בדידה", "מכרה", "קיים"]
def paragraph3 : List String := ["הא", "מדרישא", "שמעת", "מינה", "היתה", "כתובתה", "מאתים", "ומכרה", "שוה", "מנה", "במאתים", "או", "שוה", "מאתים", "במנה", "נתקבלה", "כתובתה"]
def paragraph4 : List String := ["מהו", "דתימא", "התם", "הוא", "דאיסתלקא", "לה", "מהאי", "ביתא", "לגמרי", "אבל", "הכא", "ניגזור", "מנה", "ראשון", "אטו", "מנה", "אחרון", "קא", "משמע", "לן"]
def paragraph7 : List String := ["או", "דלמא", "אמר", "ליה", "לא", "ניחא", "לי", "דליפשו", "שטרי", "עילואי"]
def paragraph11 : List String := ["אי", "הכי", "שליח", "אמאי", "מעל", "אטלית"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph7 ++ paragraph11
def context98bp10 : List String := ["אמר", "רב", "הונא", "בריה", "דרב", "נתן", "לא", "בדאוזיל"]
def context99ap6 : List String := ["כי", "תיבעי", "לך", "דאמר", "ליה", "זיל", "זבין", "לי", "כורא", "ואזיל", "וזבין", "ליה", "ליתכא", "מאי", "מי", "אמרינן", "א\"ל", "דטבא", "לך", "עבדי", "לך", "דאי", "לא", "מצטרכי", "לך", "זוזי", "לא", "מצית", "הדרת", "ביה"]
def context99ap8 : List String := ["אמר", "רבי", "חנינא", "מסורא", "תא", "שמע", "נתן", "לו", "דינר", "של", "זהב", "ואמר", "לו", "הבא", "לי", "חלוק", "והלך", "והביא", "לו", "בשלש", "חלוק", "ובשלש", "טלית", "שניהם", "מעלו"]
def context99ap10 : List String := ["הכא", "במאי", "עסקינן", "דאייתי", "ליה", "שוה", "שש", "בשלש"]
def authorized (balance sold : Nat) := decide (sold ≤ balance)
def deeds (split : Bool) := if split then 2 else 1
def diverted (total coat : Nat) := total - coat
def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-rav-natan» then decide ((context98bp10.drop 0).take 6 = ["אמר", "רב", "הונא", "בריה", "דרב", "נתן"]) else
  if p = «rav-hanina-from-sura» then decide ((context99ap8.drop 0).take 4 = ["אמר", "רבי", "חנינא", "מסורא"]) else
  false

theorem lastDinar  :
    (inPassage «rav-huna-b-rav-natan» = true ∧
     (words.drop 20).take 4 = ["יפה", "מנה", "ודינר", "במנה"] ∧
     (words.drop 41).take 3 = ["טעמא", "דאוזיל", "בדיתמי"]) ∧
    (authorized 100 101 = false ∧ authorized 100 100 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem earlierSales  :
    ((words.drop 63).take 2 = ["נתקבלה", "כתובתה"] ∧
     (words.drop 76).take 6 = ["ניגזור", "מנה", "ראשון", "אטו", "מנה", "אחרון"]) ∧
    (authorized 400 200 = true ∧ authorized (400-300) 101 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem moreDeeds  :
    ((words.drop 89).take 6 = ["לא", "ניחא", "לי", "דליפשו", "שטרי", "עילואי"]) ∧
    (((context99ap6.drop 5).take 8 = ["זיל", "זבין", "לי", "כורא", "ואזיל", "וזבין", "ליה", "ליתכא"]) ∧ (deeds true > deeds false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem cloak  :
    (inPassage «rav-hanina-from-sura» = true ∧
     (words.drop 97).take 4 = ["שליח", "אמאי", "מעל", "אטלית"]) ∧
    (((context99ap10.drop 3).take 5 = ["דאייתי", "ליה", "שוה", "שש", "בשלש"]) ∧ (diverted 6 3 = 3 ∧ 3 + diverted 6 3 = 6)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SalesInStagesAndCloth
