import VerifiedTalmud.Catalog
/-! 28b:8–10. Then the blood of life flows; afterward it congeals. The first flag marks the time of slaughter, the second piercing. One may pierce them even with a thorn and it is valid; the second flag marks a knife. -/
namespace Talmud.PiercingTheVeinsWithAThorn
open Catalog

def paragraph8 : List String := ["הכי", "קאמרי", "לה", "מה", "לי", "לנקבן", "בשעת", "שחיטה", "מה", "לי", "לנקבן", "שלא", "בשעת", "שחיטה", "והוא", "סבר", "בשעת", "שחיטה", "אתי", "דם", "דחיים", "שלא", "בשעת", "שחיטה", "לא", "אתי", "דם", "דקריר"]
def paragraph9 : List String := ["בעי", "ר'", "ירמיה", "וורידין", "לרבי", "יהודה", "שהה", "בהן", "דרס", "בהן", "מהו"]
def paragraph10 : List String := ["א\"ל", "ההוא", "סבא", "הכי", "אמר", "רבי", "אלעזר", "ואמרי", "לה", "אמר", "ליה", "ההוא", "סבא", "לרבי", "אלעזר", "הכי", "אמר", "רבי", "יוחנן", "מנקבן", "בקוץ", "והן", "כשרין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev bloodFlows (duringSlaughter pierced : Bool) := duringSlaughter && pierced
abbrev veinsValid (pierced withKnife : Bool) := pierced

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 33).take 1 = ["יהודה"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 30).take 1 = ["ירמיה"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 45).take 1 = ["אלעזר"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 57).take 1 = ["יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 5 = ["בשעת", "שחיטה", "אתי", "דם", "דחיים"]) ∧
    (bloodFlows true true = true ∧ bloodFlows false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 58).take 4 = ["מנקבן", "בקוץ", "והן", "כשרין"]) ∧
    (veinsValid true false = true ∧ veinsValid false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PiercingTheVeinsWithAThorn
