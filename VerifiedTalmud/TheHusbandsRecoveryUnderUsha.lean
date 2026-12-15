import VerifiedTalmud.Catalog
/-! 35a:15. Yosei bar Ḥanina reports the Usha enactment. For usufruct property already sold in the husband’s lifetime the remaining stated condition is her death. The test records the scope of this enactment alone. It leaves other bases for recovery open. -/
namespace Talmud.TheHusbandsRecoveryUnderUsha
open Catalog

def words : List String := ["דאמר", "רבי", "יוסי", "בר", "חנינא", "באושא", "התקינו", "האשה", "שמכרה", "בנכסי", "מלוג", "בחיי", "בעלה", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות"]

abbrev covered (usufruct soldDuringLife died : Bool) := usufruct && soldDuringLife && died

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 1).take 4 = ["רבי", "יוסי", "בר", "חנינא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 5).take 9 = ["באושא", "התקינו", "האשה", "שמכרה", "בנכסי", "מלוג", "בחיי", "בעלה", "ומתה"]) ∧
    (covered true true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (u s : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 14).take 4 = ["הבעל", "מוציא", "מיד", "הלקוחות"]) ∧
    (covered u s true = true ↔ u = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases s <;> decide

end Talmud.TheHusbandsRecoveryUnderUsha
