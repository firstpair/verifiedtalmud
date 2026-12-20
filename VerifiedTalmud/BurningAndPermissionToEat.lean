import VerifiedTalmud.Catalog
/-! 8a:1. Rabbi Ḥanina reads Rabbi Akiva as distinguishing effect for burning from permission to eat. Assume no other defect. The first coordinate concerns only the special burning case. With the meat outside, the consumption result is constant. The remaining coordinate still distinguishes performance from nonperformance. -/
namespace Talmud.BurningAndPermissionToEat
open Catalog

def words : List String := ["אבל", "לאכילה", "הוא", "דלא", "מרצה"]
def context7bp18 : List String := ["אמר", "ר'", "חנינא", "ליוצאין", "ור\"ע", "היא"]
def context7bp19 : List String := ["כי", "אמר", "ר\"ע", "זריקה", "מועלת", "ליוצא", "לשריפה"]
def context7bp17 : List String := ["מעילה", "הוא", "דליכא", "הא", "איסורא", "איכא", "ואמאי", "הא", "ממונא", "דבעלים", "הוא"]


def effects (outside applied : Bool) := (outside && applied, !outside && applied)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((context7bp18.drop 2).take 2 = ["חנינא", "ליוצאין"]) else
  if p = «rabbi-akiva» then decide ((context7bp19.drop 0).take 3 = ["כי", "אמר", "ר\"ע"]) else
  false

theorem limitedEffect (o a : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (context7bp17.drop 7).take 4 = ["הא", "ממונא", "דבעלים", "הוא"] ∧
     (context7bp19.drop 3).take 4 = ["זריקה", "מועלת", "ליוצא", "לשריפה"] ∧
     (words.drop 0).take 5 = ["אבל", "לאכילה", "הוא", "דלא", "מרצה"]) ∧
    (effects o a = (true,false) ↔ o = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases a <;> decide

theorem unresolvedByFood (a b : Bool) :
    ((context7bp19.drop 3).take 4 = ["זריקה", "מועלת", "ליוצא", "לשריפה"] ∧
     (words.drop 1).take 4 = ["לאכילה", "הוא", "דלא", "מרצה"]) ∧
    ((effects true a).2 = false ∧ (effects true a ≠ effects true b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.BurningAndPermissionToEat
