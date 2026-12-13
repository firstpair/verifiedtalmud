import VerifiedTalmud.Catalog
/-! Sanhedrin 70a:17. Count the thirteen narrative verbs in the
quoted wine passage. The printed excerpt includes a continuation marker.
Filter by first letter then exclude the three nonverbal tokens explicitly.
The grammatical classification is editorial. The count is checked on words. -/
namespace Talmud.VavCount
open Catalog

def verse : List String := ["ויחל", "נח", "איש", "האדמה", "ויטע", "כרם", "וישת", "מן", "היין", "וישכר", "ויתגל", "בתוך", "אהלו", "וירא", "חם", "אבי", "כנען", "את", "ערות", "אביו", "ויגד", "לשני", "אחיו", "בחוץ", "ויקח", "שם", "ויפת", "את", "השמלה", "וישימו", "על", "שכם", "שניהם", "וילכו", "אחורנית", "ויכסו", "את", "ערות", "אביהם", "ופניהם", "וגו'", "וייקץ", "נח", "מיינו", "וידע", "את", "אשר", "עשה", "לו", "בנו", "הקטן"]

def initialVav := verse.filter (fun w => w.toList.head? == some 'ו')
def narrative := initialVav.filter (fun w => !(["ויפת","ופניהם","וגו'"].contains w))
def named (p : Person) (w : String) :=
  (p = «noah» ∧ w = "נח") ∨ (p = «ham» ∧ w = "חם") ∨ (p = «shem» ∧ w = "שם") ∨
  (p = «yefet» ∧ w = "ויפת") ∨ (p = «canaan» ∧ w = "כנען")
theorem tally : initialVav.length = 16 ∧ narrative.length = 13 ∧ narrative.Nodup := by decide
theorem sequence : narrative = ["ויחל","ויטע","וישת","וישכר","ויתגל","וירא","ויגד",
    "ויקח","וישימו","וילכו","ויכסו","וייקץ","וידע"] := by decide
theorem exception (p : Person) (w : String) (h : named p w) :
    w ∈ initialVav ↔ p = «yefet» := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
theorem removeName (w : String) (h : named «yefet» w) : w ∈ initialVav ∧ w ∉ narrative := by
  refine ⟨(exception _ _ h).mpr rfl,?_⟩
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩|⟨h,rfl⟩ <;> decide
theorem appearances : verse.count "נח" = 2 ∧ verse.count "חם" = 1 ∧
    verse.count "שם" = 1 ∧ verse.count "ויפת" = 1 ∧ verse.count "כנען" = 1 := by decide

end Talmud.VavCount
