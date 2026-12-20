import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 28b:16, 28b:17, 28b:18. Use six illustrative brothers as distinct roles. Number events from one. Issachar is born after Reuven dies and before Levi marries. Zebulun is born after Shimon dies and before Yehuda marries. Model the proposed reading in which a remarriage before the younger brother’s birth removes this particular obstacle. Test births at positions two and five only. Other grounds of exclusion are outside the comparison. Apply the question in the Gemara. With no second remarriage, keep the second interval open through both births, using seven as an endpoint beyond the listed events. Compare only the pattern of exclusions. -/
namespace Talmud.TheBirthsBetweenTwoMarriages
open Catalog

def paragraph16 : List String := ["ראובן", "ושמעון", "נשואין", "שתי", "אחיות", "לוי", "ויהודה", "נשואין", "שתי", "נכריות", "מת", "ראובן", "נולד", "יששכר", "וייבם", "לוי", "מת", "שמעון", "נולד", "זבולן", "וייבם", "יהודה", "מתו", "לוי", "ויהודה", "בלא", "בנים", "ונפלו", "להו", "קמי", "יששכר", "וזבולן"]
def paragraph17 : List String := ["האסורה", "לזה", "מותרת", "לזה", "והאסורה", "לזה", "מותרת", "לזה", "ואחותה", "שהיא", "יבמתה"]
def paragraph18 : List String := ["ל\"ל", "ייבם", "יהודה", "בלא", "ייבם", "יהודה", "נמי", "משכחת", "לה"]
def words : List String := paragraph16 ++ paragraph17 ++ paragraph18

def events (includeLast : Bool) : List Person :=
  [«reuv-example-yevamot»,«issachar-example-yevamot»,«levi-example-yevamot»,«shimon-example-yevamot»,«zebulun-example-yevamot»] ++ if includeLast then [«yehuda-example-yevamot»] else []
def excluded (birth death remarriage : Nat) := decide (death < birth ∧ birth < remarriage)
def first (b : Nat) := excluded b 1 3
def second (b : Nat) (last : Bool) := excluded b 4 (if last then 6 else 7)

def inPassage (p : Person) : Bool :=
  if p = «reuv-example-yevamot» then decide ((words.drop 0).take 1 = ["ראובן"]) else
  if p = «shimon-example-yevamot» then decide ((words.drop 1).take 1 = ["ושמעון"]) else
  if p = «levi-example-yevamot» then decide ((words.drop 5).take 1 = ["לוי"]) else
  if p = «yehuda-example-yevamot» then decide ((words.drop 6).take 1 = ["ויהודה"]) else
  if p = «issachar-example-yevamot» then decide ((words.drop 13).take 1 = ["יששכר"]) else
  if p = «zebulun-example-yevamot» then decide ((words.drop 19).take 1 = ["זבולן"]) else
  false

theorem sixDistinctRoles :
    (inPassage «reuv-example-yevamot» = true ∧
     inPassage «shimon-example-yevamot» = true ∧
     inPassage «levi-example-yevamot» = true ∧
     inPassage «yehuda-example-yevamot» = true ∧
     inPassage «issachar-example-yevamot» = true ∧
     inPassage «zebulun-example-yevamot» = true ∧
     (words.drop 0).take 10 = ["ראובן", "ושמעון", "נשואין", "שתי", "אחיות", "לוי", "ויהודה", "נשואין", "שתי", "נכריות"] ∧
     (words.drop 10).take 12 = ["מת", "ראובן", "נולד", "יששכר", "וייבם", "לוי", "מת", "שמעון", "נולד", "זבולן", "וייבם", "יהודה"]) ∧
    ((events true).Nodup ∧ (events true).take 3 = [«reuv-example-yevamot»,«issachar-example-yevamot»,«levi-example-yevamot»] ∧ (events true).drop 3 = [«shimon-example-yevamot»,«zebulun-example-yevamot»,«yehuda-example-yevamot»]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem oppositeRestrictions (younger : Bool) :
    (inPassage «issachar-example-yevamot» = true ∧
     inPassage «zebulun-example-yevamot» = true ∧
     (words.drop 32).take 8 = ["האסורה", "לזה", "מותרת", "לזה", "והאסורה", "לזה", "מותרת", "לזה"]) ∧
    (let b := if younger then 5 else 2; first b ≠ second b true ∧ (first b = true ↔ younger = false)) := by
  refine ⟨by decide, ?_⟩
  cases younger <;> decide

theorem fiveBrothers (younger : Bool) :
    (inPassage «yehuda-example-yevamot» = true ∧
     inPassage «issachar-example-yevamot» = true ∧
     inPassage «zebulun-example-yevamot» = true ∧
     (words.drop 43).take 9 = ["ל\"ל", "ייבם", "יהודה", "בלא", "ייבם", "יהודה", "נמי", "משכחת", "לה"]) ∧
    (let b := if younger then 5 else 2; second b true = second b false ∧ events false = (events true).take 5 ∧ first b ≠ second b false) := by
  refine ⟨by decide, ?_⟩
  cases younger <;> decide

end Talmud.TheBirthsBetweenTwoMarriages
