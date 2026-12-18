import VerifiedTalmud.Catalog
/-! 33a:7. Count the categories of consecrated animals. Levi includes all of them, even a blemished animal and birds. At 33a:6 Rabbi Yohanan uses “it” to exclude an animal blemished from the outset, which leaves exactly one category excluded. -/
namespace Talmud.NothingLeftForIt
open Catalog

def words : List String := ["ולתנא", "דבי", "לוי", "דאמר", "דאפילו", "בעל", "מום", "מעיקרו", "בכלל", "העמדה", "והערכה", "דתני", "לוי", "הכל", "היו", "בכלל", "העמדה", "והערכה", "ואפילו", "בעל", "מום", "מעיקרו", "וכן", "תני", "(ר')", "לוי", "במתניתיה", "ואפי'", "חיה", "ואפילו", "עופות", "והכתיב", "אותה", "קשיא"]

def context33ap6 : List String := ["ורבי", "יוחנן", "אותה", "למעוטי", "מאי", "למעוטי", "בעל", "מום", "מעיקרו"]
def context33ap7 : List String := ["ולתנא", "דבי", "לוי", "דאמר", "דאפילו", "בעל", "מום", "מעיקרו", "בכלל", "העמדה", "והערכה", "דתני", "לוי", "הכל", "היו", "בכלל", "העמדה", "והערכה", "ואפילו", "בעל", "מום", "מעיקרו", "וכן", "תני", "(ר')", "לוי", "במתניתיה", "ואפי'", "חיה", "ואפילו", "עופות", "והכתיב", "אותה", "קשיא"]
abbrev excluded2174 (included total : Nat) := total - included
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context33ap6.drop 0).take 2 = ["ורבי", "יוחנן"]) else
  if p = «levi-b-sisi» then decide ((context33ap7.drop 12).take 1 = ["לוי"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 0).take 11 = ["ולתנא", "דבי", "לוי", "דאמר", "דאפילו", "בעל", "מום", "מעיקרו", "בכלל", "העמדה", "והערכה"]) ∧
    (excluded2174 t t = 0) := by
  refine ⟨by decide, ?_⟩
  unfold excluded2174
  omega

theorem consequence (t : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «levi-b-sisi» = true ∧
     (words.drop 31).take 3 = ["והכתיב", "אותה", "קשיא"]) ∧
    (0 < t → excluded2174 (t - 1) t = 1 ∧ ¬ 1 ≤ excluded2174 t t) := by
  refine ⟨by decide, ?_⟩
  unfold excluded2174
  omega

end Talmud.NothingLeftForIt
