import VerifiedTalmud.Catalog
/-! 18b:9–11. A true flag selects the view of Rav and Rabbi Ḥanina. Rabbi Yoḥanan and Rabbi Yehoshua ben Levi tie only the four fasts to the building of the Temple. -/
namespace Talmud.FastScrollAnnulled
open Catalog

def paragraph9 : List String := ["איתמר", "רב", "ורבי", "חנינא", "אמרי", "בטלה", "מגילת", "תענית", "רבי", "יוחנן", "וריב\"ל", "אמרי", "לא", "בטלה", "מגילת", "תענית"]
def paragraph10 : List String := ["רב", "ורבי", "חנינא", "אמרי", "בטלה", "מגילת", "תענית", "הכי", "קאמר", "בזמן", "שיש", "שלום", "יהיו", "לששון", "ולשמחה", "אין", "שלום", "צום", "והנך", "נמי", "כי", "הני"]
def paragraph11 : List String := ["רבי", "יוחנן", "ורבי", "יהושע", "בן", "לוי", "אמרי", "לא", "בטלה", "מגילת", "תענית", "הני", "הוא", "דתלינהו", "רחמנא", "בבנין", "בהמ\"ק", "אבל", "הנך", "כדקיימי", "קיימי"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev annulled (firstView : Bool) := firstView
abbrev festiveStill (scrollDay firstView : Bool) := scrollDay && !firstView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 1).take 3 = ["רב", "ורבי", "חנינא"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 3).take 1 = ["חנינא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 3 = ["רבי", "יוחנן", "ורבי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 41).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 5).take 3 = ["בטלה", "מגילת", "תענית"] ∧
     (words.drop 12).take 4 = ["לא", "בטלה", "מגילת", "תענית"]) ∧
    (annulled a ≠ annulled b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (v : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 55).take 4 = ["אבל", "הנך", "כדקיימי", "קיימי"]) ∧
    (festiveStill true v = true ↔ v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.FastScrollAnnulled
