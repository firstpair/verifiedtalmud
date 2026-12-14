import VerifiedTalmud.Catalog
/-! 136b:1–4. The father kept the produce for life and the son sold. A true flag is Rabbi Yoḥanan’s principle that owning the produce is like owning the land. In the case of first fruits the one who bought the produce recites exactly on the principle that defeats the buyer here. -/
namespace Talmud.UsufructAndOwnership
open Catalog

def paragraph1 : List String := ["אמר", "רבי", "יוחנן", "לא", "קנה", "לוקח", "וריש", "לקיש", "אמר", "קנה", "לוקח"]
def paragraph2 : List String := ["רבי", "יוחנן", "אמר", "לא", "קנה", "לוקח", "קנין", "פירות", "כקנין", "הגוף", "דמי"]
def paragraph3 : List String := ["וריש", "לקיש", "אמר", "קנה", "לוקח", "קנין", "פירות", "לאו", "כקנין", "הגוף", "דמי"]
def paragraph4 : List String := ["והא", "איפליגו", "בה", "חדא", "זימנא", "דאיתמר", "המוכר", "שדהו", "לפירות", "רבי", "יוחנן", "אמר", "מביא", "וקורא", "וריש", "לקיש", "אמר", "מביא", "ואינו", "קורא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev buyerAcquires (usufructIsOwnership : Bool) := !usufructIsOwnership
abbrev recites (usufructIsOwnership : Bool) := usufructIsOwnership

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "יוחנן", "לא", "קנה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 6).take 4 = ["וריש", "לקיש", "אמר", "קנה"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 17).take 5 = ["קנין", "פירות", "כקנין", "הגוף", "דמי"]) ∧
    (buyerAcquires u = false ↔ u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 42).take 11 = ["רבי", "יוחנן", "אמר", "מביא", "וקורא", "וריש", "לקיש", "אמר", "מביא", "ואינו", "קורא"]) ∧
    (recites u = !buyerAcquires u) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UsufructAndOwnership
