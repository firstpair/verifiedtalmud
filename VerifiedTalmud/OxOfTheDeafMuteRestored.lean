import VerifiedTalmud.Catalog
/-! 39a:3–5. The first flag marks a competent owner, the second an ox of a deaf-mute, imbecile or minor forewarned in the presence of a court-appointed steward. The first flag marks the owner’s recovery or majority, the second the view of Rabbi Meir, who returns the ox to innocuous status; Rabbi Yose keeps its forewarned status. -/
namespace Talmud.OxOfTheDeafMuteRestored
open Catalog

def paragraph3 : List String := ["מתני׳", "שור", "של", "פקח", "שנגח", "שור", "של", "חרש", "שוטה", "וקטן", "חייב", "ושל", "חרש", "שוטה", "וקטן", "שנגח", "שור", "של", "פקח", "פטור"]
def paragraph4 : List String := ["שור", "של", "חרש", "שוטה", "וקטן", "שנגח", "בית", "דין", "מעמידין", "להן", "אפוטרופוס", "ומעידין", "להן", "בפני", "אפוטרופוס"]
def paragraph5 : List String := ["נתפקח", "החרש", "נשתפה", "השוטה", "והגדיל", "הקטן", "חזר", "לתמותו", "דברי", "ר\"מ", "רבי", "יוסי", "אומר", "הרי", "הוא", "בחזקתו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev liable (ownerCompetent forewarnedBeforeSteward : Bool) := ownerCompetent || forewarnedBeforeSteward
abbrev staysForewarned (ownerRecovered meirView : Bool) := !(ownerRecovered && meirView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 45).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 1).take 10 = ["שור", "של", "פקח", "שנגח", "שור", "של", "חרש", "שוטה", "וקטן", "חייב"] ∧
     (words.drop 26).take 5 = ["בית", "דין", "מעמידין", "להן", "אפוטרופוס"]) ∧
    (liable true w = true ∧ liable false false = false ∧ liable false true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 41).take 2 = ["חזר", "לתמותו"] ∧
     (words.drop 48).take 3 = ["הרי", "הוא", "בחזקתו"]) ∧
    (staysForewarned true true = false ∧ staysForewarned true false = true ∧ staysForewarned false m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OxOfTheDeafMuteRestored
