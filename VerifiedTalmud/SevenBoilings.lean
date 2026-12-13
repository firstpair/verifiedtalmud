import VerifiedTalmud.Catalog
/-! 25b:6. The comparison uses seven boilings. On that count no steps remain precisely when seven or more are complete. In the preparation described before the final course, each boiling up to the seventh reduces the number remaining by one. -/
namespace Talmud.SevenBoilings
open Catalog

def words : List String := ["ממשמע", "שנאמר", "ויעזבו", "את", "ה'", "איני", "יודע", "שלא", "עבדוהו", "ומה", "ת\"ל", "ולא", "עבדוהו", "א\"ר", "אלעזר", "אמר", "הקב\"ה", "אפילו", "כתורמוס", "הזה", "ששולקין", "אותו", "שבע", "פעמים", "ואוכלין", "אותו", "בקנוח", "סעודה", "לא", "עשאוני", "בני"]

def left (n : Nat) := 7 - n

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 14).take 1 = ["אלעזר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 17).take 7 = ["אפילו", "כתורמוס", "הזה", "ששולקין", "אותו", "שבע", "פעמים"]) ∧
    (left n = 0 ↔ 7 ≤ n) := by
  refine ⟨by decide, ?_⟩
  unfold left
  omega

theorem consequence (n : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 24).take 4 = ["ואוכלין", "אותו", "בקנוח", "סעודה"]) ∧
    (n < 7 → left (n+1) + 1 = left n) := by
  refine ⟨by decide, ?_⟩
  unfold left
  omega

end Talmud.SevenBoilings
