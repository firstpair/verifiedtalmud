import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 125a:7–8. The reply at 125a:9 changes the quantity between clauses. Express the comparison in any common subdivision of an olive-bulk. The later amount is necessarily larger. Fix the relevant threshold for each carcass. Accessibility matters only given sufficient marrow. Separately, Mari bar Avuh reports Rabbi Yitzḥak’s explanation for sacred bones that served as a base for leftovers. -/
namespace Talmud.DifferentQuantitiesInsideBones
open Catalog

def paragraph7 : List String := ["במאי", "אוקימתא", "דליכא", "כזית", "אי", "הכי", "במוקדשים", "אמאי", "מטמא"]
def paragraph8 : List String := ["ותו", "קולית", "נבלה", "וקולית", "השרץ", "כי", "ניקבו", "אמאי", "מטמאו"]

def words : List String := paragraph7 ++ paragraph8
def context125ap10 : List String := ["רישא", "קמ\"ל", "דמוח", "מבפנים", "אינו", "מעלה", "ארוכה", "מבחוץ", "מוקדשין", "מאי", "קמ\"ל", "שימוש", "נותר", "מילתא", "היא", "דאמר", "מרי", "בר", "אבוה", "אמר", "רבי", "יצחק", "עצמות", "קדשים", "ששימשו", "נותר", "מטמאין", "את", "הידים", "הואיל", "ונעשה", "בסיס", "לדבר", "האסור"]
def context125ap9 : List String := ["הא", "לא", "קשיא", "רישא", "דליכא", "כזית", "סיפא", "דאיכא", "כזית", "ומאי", "קמ\"ל", "מילי", "מילי", "קא", "משמע", "לן"]
def fits (early later : Nat) (size : Nat) := early < size ∧ size ≤ later
def contact (sufficient openBone : Bool) := sufficient && openBone
def inPassage (p : Person) : Bool :=
  if p = «rav-mari-b-avuh» then decide ((context125ap10.drop 16).take 3 = ["מרי", "בר", "אבוה"]) else
  if p = «rabbi-yitzhak» then decide ((context125ap10.drop 19).take 3 = ["אמר", "רבי", "יצחק"]) else
  false

theorem textualCase (a b unit : Nat) :
    ((words.drop 0).take 4 = ["במאי", "אוקימתא", "דליכא", "כזית"] ∧
     (words.drop 6).take 3 = ["במוקדשים", "אמאי", "מטמא"]) ∧
    (((context125ap9.drop 3).take 6 = ["רישא", "דליכא", "כזית", "סיפא", "דאיכא", "כזית"] ∧ (context125ap10.drop 22).take 7 = ["עצמות", "קדשים", "ששימשו", "נותר", "מטמאין", "את", "הידים"]) ∧ (fits a b unit → a < b ∧ ¬ fits a a unit)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold fits
  omega

theorem consequence (enough : Bool) :
    (inPassage «rav-mari-b-avuh» = true ∧
     inPassage «rabbi-yitzhak» = true ∧
     (words.drop 10).take 8 = ["קולית", "נבלה", "וקולית", "השרץ", "כי", "ניקבו", "אמאי", "מטמאו"]) ∧
    (((context125ap9.drop 3).take 6 = ["רישא", "דליכא", "כזית", "סיפא", "דאיכא", "כזית"] ∧ (context125ap10.drop 22).take 7 = ["עצמות", "קדשים", "ששימשו", "נותר", "מטמאין", "את", "הידים"]) ∧ (contact enough true ≠ contact enough false ↔ enough = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases enough <;> decide

end Talmud.DifferentQuantitiesInsideBones
