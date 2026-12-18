import VerifiedTalmud.Catalog
/-! 110a:1–2. Abaye and Rava dispute the status of wood at 109b:7. Model the two replies to the inherited-tree objection as sufficient explanations within this example. The first reads the trees as aging later. The second reply treats the trees as the entire principal because the underlying field belongs to someone else. Compare the explanatory premises only. -/
namespace Talmud.PreservingThePrincipalOfInheritedTrees
open Catalog

def paragraph1 : List String := ["ימכרו", "לעצים", "וילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות", "אימא", "והזקינו"]
def paragraph2 : List String := ["ואיבעית", "אימא", "לאו", "מי", "אוקימנא", "לההיא", "כגון", "שנפלו", "לה", "בשדה", "אחרת", "דקא", "כליא", "קרנא:"]

def words : List String := paragraph1 ++ paragraph2
def context109bp7 : List String := ["ההוא", "גברא", "דמשכין", "פרדיסא", "לחבריה", "לעשר", "שנין", "וקש", "לחמש", "שנין", "אביי", "אמר", "פירא", "הוי", "רבא", "אמר", "קרנא", "הוי", "וילקח", "בו", "קרקע", "והוא", "אוכל", "פירות"]
abbrev explains1993 (ageReading agedLater ownsLand : Bool) := if ageReading then agedLater else !ownsLand
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context109bp7.drop 10).take 1 = ["אביי"]) else
  if p = «rava» then decide ((context109bp7.drop 14).take 1 = ["רבא"]) else
  false

theorem textualCase (a l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["ימכרו", "לעצים", "וילקח", "בהן", "קרקע", "והוא", "אוכל", "פירות", "אימא", "והזקינו"]) ∧
    ((explains1993 true a l && explains1993 false a l) = true ↔ a = true ∧ l = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

theorem consequence (a l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 8 = ["כגון", "שנפלו", "לה", "בשדה", "אחרת", "דקא", "כליא", "קרנא:"]) ∧
    (explains1993 true a l ≠ explains1993 false a l ↔ a = l) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases l <;> decide

end Talmud.PreservingThePrincipalOfInheritedTrees
