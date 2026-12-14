import VerifiedTalmud.Catalog
/-! 45b:23–25. The first flag says the executed man denied the principle of faith, the second that the ruling follows Rabbi Eliezer. For the Rabbis, as with the blasphemer, everyone who denies the principle is hung, and only they. The Rabbis read “put to death and hang him” as a generalization limited by the detail “a curse of God”; Rabbi Eliezer reads amplification and restriction, so every stoned man is hung. -/
namespace Talmud.HangingOnlyThoseWhoDenyThePrinciple
open Catalog

def paragraph23 : List String := ["וחכ\"א", "מה", "מקלל", "זה", "שכפר", "בעיקר", "אף", "כל", "שכפר", "בעיקר"]
def paragraph24 : List String := ["במאי", "קא", "מיפלגי", "רבנן", "דרשי", "כללי", "ופרטי", "רבי", "אליעזר", "דריש", "ריבויי", "ומיעוטי"]
def paragraph25 : List String := ["רבנן", "דרשי", "כללי", "ופרטי", "והומת", "ותלית", "כלל", "כי", "קללת", "פרט", "אי", "הוו", "מקרבי", "להדדי", "אמרינן", "אין", "בכלל", "אלא", "מה", "שבפרט", "הני", "אין", "מידי", "אחרינא", "לא"]

def words : List String := paragraph23 ++ paragraph24 ++ paragraph25
abbrev hung (deniesGod eliezerView : Bool) : Bool := deniesGod || eliezerView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 17).take 3 = ["רבי", "אליעזר", "דריש"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 1).take 9 = ["מה", "מקלל", "זה", "שכפר", "בעיקר", "אף", "כל", "שכפר", "בעיקר"]) ∧
    (hung true e = true ∧ hung false false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 13).take 9 = ["רבנן", "דרשי", "כללי", "ופרטי", "רבי", "אליעזר", "דריש", "ריבויי", "ומיעוטי"]) ∧
    (hung d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.HangingOnlyThoseWhoDenyThePrinciple
