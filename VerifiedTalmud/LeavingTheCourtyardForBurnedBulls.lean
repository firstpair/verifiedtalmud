import VerifiedTalmud.Catalog
/-! 104b:13–15. The first flag says the offering must eventually leave the courtyard, the second that its time to leave has come. Ordinary flesh that leaves is disqualified. The one who asks, ר״א, is left unnamed. Rav Yirmeya bar Abba says it follows the view that disqualifies one whose time to leave has not yet come: perhaps leaving disqualifies only flesh that need not leave at all. -/
namespace Talmud.LeavingTheCourtyardForBurnedBulls
open Catalog

def paragraph13 : List String := ["בעי", "ר\"א", "יציאה", "מהו", "שתועיל", "בפרים", "הנשרפים", "ושעירים", "הנשרפים"]
def paragraph14 : List String := ["מאי", "קמיבעיא", "ליה", "א\"ר", "ירמיה", "בר", "אבא", "אליבא", "דמ\"ד", "עדיין", "לא", "הגיע", "זמנו", "לצאת"]
def paragraph15 : List String := ["מי", "אמרינן", "ה\"מ", "בשר", "דאין", "סופו", "לצאת", "חובה", "אבל", "הני", "דסופן", "לצאת", "חובה", "לא", "או", "דלמא", "ה\"נ", "לא", "הגיע", "זמנו", "לצאת"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev disqualifiedByLeaving (mustLeaveEventually timeCame : Bool) : Bool := !mustLeaveEventually || !timeCame

def inPassage (p : Person) : Bool :=
  if p = «rav-yirmeyah-b-abba» then decide ((words.drop 13).take 3 = ["ירמיה", "בר", "אבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 2).take 7 = ["יציאה", "מהו", "שתועיל", "בפרים", "הנשרפים", "ושעירים", "הנשרפים"]) ∧
    (disqualifiedByLeaving false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-yirmeyah-b-abba» = true ∧
     (words.drop 27).take 4 = ["דאין", "סופו", "לצאת", "חובה"]) ∧
    (disqualifiedByLeaving true t = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.LeavingTheCourtyardForBurnedBulls
