import VerifiedTalmud.Catalog
/-! 45b:13–14. Rav Asi: did she not immerse to purify herself from menstruation? Rabbi Yehoshua ben Levi said the same of a man who immersed for a seminal emission. The first flag marks immersion for menstruation, the second for a seminal emission; either counts as the immersion of conversion. Rav Ḥama bar Gurya citing Rav: if the slave preempted his master and immersed for the sake of freedom, he acquires himself as a freeman. The first flag marks immersion for freedom, the second that it came before the master’s immersion for slavery. -/
namespace Talmud.ImmersionForNiddaOrKeri
open Catalog

def paragraph13 : List String := ["ההוא", "דהוו", "קרו", "ליה", "בר", "ארמייתא", "אמר", "רב", "אסי", "מי", "לא", "טבלה", "לנדותה", "ההוא", "דהוו", "קרו", "ליה", "בר", "ארמאה", "אמר", "ריב\"ל", "מי", "לא", "טבל", "לקריו"]
def paragraph14 : List String := ["אמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "הלוקח", "עבד", "מן", "העובד", "כוכבים", "וקדם", "וטבל", "לשם", "בן", "חורין", "קנה", "עצמו", "בן", "חורין", "מאי", "טעמא"]

def words : List String := paragraph13 ++ paragraph14
abbrev immersionCounts (forNidda forKeri : Bool) : Bool := forNidda || forKeri
abbrev freedBy (forFreedom beforeMaster : Bool) : Bool := forFreedom && beforeMaster

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 6).take 3 = ["אמר", "רב", "אסי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 19).take 2 = ["אמר", "ריב\"ל"]) else
  if p = «rav-hama-b-gurya» then decide ((words.drop 25).take 5 = ["אמר", "רב", "חמא", "בר", "גוריא"]) else
  if p = «rav» then decide ((words.drop 30).take 3 = ["אמר", "רב", "הלוקח"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 9).take 4 = ["מי", "לא", "טבלה", "לנדותה"]) ∧
    (immersionCounts true false = true ∧ immersionCounts false true = true ∧ immersionCounts false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rav-assi» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 37).take 9 = ["וקדם", "וטבל", "לשם", "בן", "חורין", "קנה", "עצמו", "בן", "חורין"]) ∧
    (freedBy true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.ImmersionForNiddaOrKeri
