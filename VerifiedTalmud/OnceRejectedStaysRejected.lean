import VerifiedTalmud.Catalog
/-! 12b:2–3. The third flag marks recovery or return, which does not enter the rule. Both statements are reported in the name of Rabbi Yoḥanan. -/
namespace Talmud.OnceRejectedStaysRejected
open Catalog

def paragraph2 : List String := ["אמר", "עולא", "אמר", "רבי", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "והמיר", "דת", "וחזר", "בו", "הואיל", "ונדחה", "ידחה"]
def paragraph3 : List String := ["איתמר", "נמי", "אמר", "ר'", "ירמיה", "אמר", "רבי", "אבהו", "אמר", "רבי", "יוחנן", "אכל", "חלב", "והפריש", "קרבן", "ונשתטה", "וחזר", "ונשתפה", "הואיל", "ונדחה", "ידחה"]

def words : List String := paragraph2 ++ paragraph3
abbrev stillFit (apostatized insane recovered : Bool) := !(apostatized || insane)

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["עולא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 2 = ["יוחנן", "אכל"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 20).take 1 = ["ירמיה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 23).take 1 = ["אבהו"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 9).take 7 = ["והמיר", "דת", "וחזר", "בו", "הואיל", "ונדחה", "ידחה"]) ∧
    (stillFit true false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 31).take 6 = ["ונשתטה", "וחזר", "ונשתפה", "הואיל", "ונדחה", "ידחה"]) ∧
    (stillFit false true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.OnceRejectedStaysRejected
