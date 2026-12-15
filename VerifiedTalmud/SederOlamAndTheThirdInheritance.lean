import VerifiedTalmud.Catalog
/-! 82b:2–3. The number is the inheritance counted. They have a first and a second inheritance, but not a third. The first flag is Rabbi Yosei’s view, the second that the produce grew after the return from Babylonia. Seder Olam is Rabbi Yosei’s, and for him the second sanctification never lapsed, so tithes there remain biblical. Rabbi Yosei is the Tanna Rabbi Yose ben Ḥalafta. -/
namespace Talmud.SederOlamAndTheThirdInheritance
open Catalog

def paragraph2 : List String := ["דתניא", "בסדר", "עולם", "(דברים", "ל,", "ה)", "אשר", "ירשו", "אבותיך", "וירשתה", "ירושה", "ראשונה", "ושניה", "יש", "להן", "ושלישית", "אין", "להן"]
def paragraph3 : List String := ["וא\"ר", "יוחנן", "מאן", "תנא", "סדר", "עולם", "רבי", "יוסי"]

def words : List String := paragraph2 ++ paragraph3
abbrev hadInheritance (n : Nat) : Bool := decide (1 ≤ n) && decide (n ≤ 2)
abbrev tithesBiblical (yoseView afterReturn : Bool) : Bool := !afterReturn || yoseView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 19).take 1 = ["יוחנן"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 24).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 12).take 6 = ["ושניה", "יש", "להן", "ושלישית", "אין", "להן"]) ∧
    (hadInheritance 1 = true ∧ hadInheritance 2 = true ∧ hadInheritance 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 20).take 6 = ["מאן", "תנא", "סדר", "עולם", "רבי", "יוסי"]) ∧
    (tithesBiblical true a = true ∧ tithesBiblical false a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SederOlamAndTheThirdInheritance
