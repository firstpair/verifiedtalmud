import VerifiedTalmud.Catalog
/-! 4a:4–5. The flags say whether an explanation fits Rabbi Meir and Rabbi Elazar; the number counts how many of them it fits. An attribution to Rabbi Yehuda alone fits neither, while the preferred reading fits both. An unattributed mishna follows Rabbi Meir, and in bills of divorce the halakha follows Rabbi Elazar, the Tanna Rabbi Elazar ben Shamua; an explanation scores for each principle it satisfies. -/
namespace Talmud.UnattributedMishnaFollowsMeir
open Catalog

def paragraph4 : List String := ["ומעיקרא", "מאי", "טעמא", "לא", "מוקמינן", "לה", "כר'", "יהודה"]
def paragraph5 : List String := ["מהדרינן", "אר\"מ", "דסתם", "מתני'", "ר\"מ", "מהדרינן", "אר'", "אלעזר", "דקי\"ל", "הילכתא", "כוותיה", "בגיטין"]

def words : List String := paragraph4 ++ paragraph5
abbrev fits (meir elazar : Bool) : Nat := (if meir then 1 else 0) + (if elazar then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 6).take 2 = ["כר'", "יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 3 = ["דסתם", "מתני'", "ר\"מ"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 14).take 2 = ["אר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 0).take 8 = ["ומעיקרא", "מאי", "טעמא", "לא", "מוקמינן", "לה", "כר'", "יהודה"]) ∧
    (fits false false = 0 ∧ fits true true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 8).take 5 = ["מהדרינן", "אר\"מ", "דסתם", "מתני'", "ר\"מ"]) ∧
    (fits m e = 2 ↔ m = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases e <;> decide

end Talmud.UnattributedMishnaFollowsMeir
