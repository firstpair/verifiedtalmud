import VerifiedTalmud.Catalog
/-! 17a:6–7. Rabbi Yohanan’s answer reported by Rabba bar bar Hana: “he fulfilled” may be said of anyone, “he taught” was Hezekiah’s alone. The flags mark fulfilling, teaching, and an ordinary dead man. Study for oneself ranks below practice; teaching others ranks above it. The flags mark teaching others and study for one’s own knowledge. -/
namespace Talmud.LearningForOneselfAndForOthers
open Catalog

def paragraph6 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "הוה", "אזילנא", "בהדיה", "דר'", "יוחנן", "למשאל", "שמעתא", "כי", "הוה", "עייל", "לבית", "הכסא", "והוה", "בעינא", "מיניה", "מלתא", "לא", "פשיט", "לן", "עד", "דמשי", "ידיה", "ומנח", "תפילין", "ומברך", "והדר", "אמר", "לן", "אפילו", "קיים", "אמרינן", "לימד", "לא", "אמרינן"]
def paragraph7 : List String := ["והאמר", "מר", "גדול", "למוד", "תורה", "שהלמוד", "מביא", "לידי", "מעשה", "ל\"ק", "הא", "למיגמר", "הא", "לאגמורי"]

def words : List String := paragraph6 ++ paragraph7
abbrev honoredAtBurial (fulfilled taughtOthers ordinaryDead : Bool) := fulfilled && (!ordinaryDead || !taughtOthers)
abbrev ranksAbovePractice (teachingOthers forOwnKnowledge : Bool) := teachingOthers && !forOwnKnowledge

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 1).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 1 = ["יוחנן"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 5 = ["אפילו", "קיים", "אמרינן", "לימד", "לא"]) ∧
    (honoredAtBurial true false o = true ∧ honoredAtBurial true true true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 49).take 4 = ["הא", "למיגמר", "הא", "לאגמורי"]) ∧
    (ranksAbovePractice true false = true ∧ ranksAbovePractice t true = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LearningForOneselfAndForOthers
