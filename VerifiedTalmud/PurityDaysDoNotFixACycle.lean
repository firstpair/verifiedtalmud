import VerifiedTalmud.Catalog
/-! 11b:2–3. The first flag marks a cycle begun in the days of purity, the second one ending in the days of impurity; such a cycle is not fixed. The first flag marks Rav’s one-source view; the second a cycle fixed across the two periods, which never happens. Levi holds there are two sources. -/
namespace Talmud.PurityDaysDoNotFixACycle
open Catalog

def paragraph2 : List String := ["ואבע\"א", "מי", "קתני", "מבקשת", "לישב", "יושבת", "קתני", "אי", "יושבת", "מאי", "למימרא", "מהו", "דתימא", "תיבדוק", "דדילמא", "קבעה", "לה", "וסת", "קמ\"ל", "דמעין", "טהור", "למעין", "טמא", "לא", "קבעה"]
def paragraph3 : List String := ["הניחא", "ללוי", "דאמר", "שני", "מעינות", "הם", "אלא", "לרב", "דאמר", "מעין", "אחד", "הוא", "תבדוק", "דילמא", "קבעה", "לה", "וסת", "אפילו", "הכי", "מימי", "טהרה", "לימי", "טומאה", "לא", "קבעה"]

def words : List String := paragraph2 ++ paragraph3
abbrev cycleFixed (startsInPurity endsInImpurity : Bool) := !(startsInPurity && endsInImpurity)
abbrev mustExamine (oneSourceView fixedAcross : Bool) := oneSourceView && fixedAcross

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 25).take 3 = ["הניחא", "ללוי", "דאמר"]) else
  if p = «rav» then decide ((words.drop 31).take 3 = ["אלא", "לרב", "דאמר"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 6 = ["דמעין", "טהור", "למעין", "טמא", "לא", "קבעה"]) ∧
    (cycleFixed true e = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (o : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rav» = true ∧
     (words.drop 44).take 6 = ["מימי", "טהרה", "לימי", "טומאה", "לא", "קבעה"]) ∧
    (mustExamine o false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.PurityDaysDoNotFixACycle
