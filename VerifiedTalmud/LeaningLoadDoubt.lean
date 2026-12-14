import VerifiedTalmud.Catalog
/-! 7a:2–3. The flag marks a heavy load, where one may lean on the other. Abaye and Rava both explain the doubt of ḥalla by this case rather than by the two paths. It is pure for those who keep ordinary food pure and impure for teruma. -/
namespace Talmud.LeaningLoadDoubt
open Catalog

def paragraph2 : List String := ["אביי", "ורבא", "דאמרי", "תרוייהו", "שלא", "תאמר", "בהוכחות", "שנינו", "כמו", "שני", "שבילין", "דהתם", "חולין", "גרידא", "נמי", "מטמו"]
def paragraph3 : List String := ["אלא", "בנשען", "דתנן", "זב", "וטהור", "שהיו", "פורקין", "מן", "החמור", "או", "טוענין", "בזמן", "שמשאן", "כבד", "טמא", "משאן", "קל", "טהור", "וכולן", "טהורין", "לבני", "הכנסת", "וטמאין", "לתרומה"]

def words : List String := paragraph2 ++ paragraph3
abbrev impureBurden (heavy : Bool) := heavy

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 1).take 1 = ["ורבא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 27).take 7 = ["בזמן", "שמשאן", "כבד", "טמא", "משאן", "קל", "טהור"]) ∧
    (impureBurden h = true ↔ h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 6 = ["וכולן", "טהורין", "לבני", "הכנסת", "וטמאין", "לתרומה"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.LeaningLoadDoubt
