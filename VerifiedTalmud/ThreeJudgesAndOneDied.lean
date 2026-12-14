import VerifiedTalmud.Catalog
/-! 165b:13–14. Three sat and one died. The flags record that three sat and that one died before signing. -/
namespace Talmud.ThreeJudgesAndOneDied
open Catalog

def paragraph13 : List String := ["רבינא", "אמר", "הכי", "שלחו", "ליה", "שלשה", "שישבו", "לקיים", "את", "השטר", "ומת", "אחד", "מהן", "צריכי", "למכתב", "במותב", "תלתא", "הוינא", "וחד", "ליתוהי", "או", "לא"]
def paragraph14 : List String := ["שלח", "להו", "אני", "איני", "כדיי", "שאתם", "שלחתם", "לי", "אלא", "כך", "דעת", "תלמידכם", "נוטה", "שצריכין", "למכתב", "במותב", "תלתא", "הוינא", "וחד", "ליתוהי"]

def words : List String := paragraph13 ++ paragraph14
abbrev remaining (judges died : Nat) : Nat := judges - died
abbrev mustWrite (threeSat oneDied : Bool) := threeSat && oneDied

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 3 = ["רבינא", "אמר", "הכי"]) else
  false

theorem textualCase (j d : Nat) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 5).take 8 = ["שלשה", "שישבו", "לקיים", "את", "השטר", "ומת", "אחד", "מהן"]) ∧
    (j = 3 → d = 1 → remaining j d = 2) := by
  refine ⟨by decide, ?_⟩
  unfold remaining
  omega

theorem consequence (t d : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 34).take 7 = ["נוטה", "שצריכין", "למכתב", "במותב", "תלתא", "הוינא", "וחד"]) ∧
    (mustWrite t d = true ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

end Talmud.ThreeJudgesAndOneDied
