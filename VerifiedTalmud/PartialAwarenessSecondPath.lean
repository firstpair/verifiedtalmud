import VerifiedTalmud.Catalog
/-! 19a:2–3. The flag marks partial awareness. The result records whether it counts as awareness. Liability is taken to require awareness. The flag marks awareness between the two entries. -/
namespace Talmud.PartialAwarenessSecondPath
open Catalog

def paragraph2 : List String := ["ואפילו", "בקמייתא", "אמר", "רבא", "הכא", "במאי", "עסקינן", "כגון", "שהלך", "בראשון", "ובשעת", "הילוכו", "בשני", "שכח", "שהלך", "בראשון", "ובהא", "פליגי", "ת\"ק", "סבר", "מקצת", "ידיעה", "כידיעה", "דמיא", "ור\"ש", "סבר", "מקצת", "ידיעה", "לאו", "כידיעה", "דמיא"]
def paragraph3 : List String := ["אמר", "מר", "הלך", "בראשון", "ונכנס", "והיזה", "וטבל", "והלך", "בשני", "ונכנס", "חייב", "אמאי", "חייב", "הא", "לא", "הוי", "ליה", "ידיעה"]

def words : List String := paragraph2 ++ paragraph3
abbrev firstView (part : Bool) := part
abbrev shimonView (_part : Bool) := false

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["רבא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 1 = ["ור\"ש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 20).take 4 = ["מקצת", "ידיעה", "כידיעה", "דמיא"] ∧
     (words.drop 26).take 5 = ["מקצת", "ידיעה", "לאו", "כידיעה", "דמיא"]) ∧
    (firstView p ≠ shimonView p ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (k : Bool) :
    (inPassage «rava» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 42).take 7 = ["אמאי", "חייב", "הא", "לא", "הוי", "ליה", "ידיעה"]) ∧
    (firstView k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.PartialAwarenessSecondPath
