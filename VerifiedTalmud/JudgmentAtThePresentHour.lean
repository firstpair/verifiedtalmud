import VerifiedTalmud.Catalog
/-! 16b:4. Encode the deeds at each hour by a natural number. Leave the assessment arbitrary and restrict its input to the selected hour. Keep the history through the hour of judgment and replace all later entries. Rabbi Yitzhak’s temporal condition makes this change immaterial. -/
namespace Talmud.JudgmentAtThePresentHour
open Catalog

def words : List String := ["וא\"ר", "יצחק", "אין", "דנין", "את", "האדם", "אלא", "לפי", "מעשיו", "של", "אותה", "שעה", "שנאמר", "(בראשית", "כא,", "יז)", "כי", "שמע", "אלהים", "אל", "קול", "הנער", "באשר", "הוא", "שם"]

def atHour110 (assess : Nat → Nat) (history : Nat → Nat) (t : Nat) := assess (history t)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 1).take 1 = ["יצחק"]) else
  false

theorem textualCase (f a b : Nat → Nat) (t : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 0).take 12 = ["וא\"ר", "יצחק", "אין", "דנין", "את", "האדם", "אלא", "לפי", "מעשיו", "של", "אותה", "שעה"]) ∧
    (a t = b t → atHour110 f a t = atHour110 f b t) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact congrArg f h

theorem consequence (f a b : Nat → Nat) (t : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     (words.drop 7).take 5 = ["לפי", "מעשיו", "של", "אותה", "שעה"] ∧
     (words.drop 22).take 3 = ["באשר", "הוא", "שם"]) ∧
    (atHour110 f (fun u => if t < u then b u else a u) t = atHour110 f a t) := by
  refine ⟨by decide, ?_⟩
  simp [atHour110]

end Talmud.JudgmentAtThePresentHour
