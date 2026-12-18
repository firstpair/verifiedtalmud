import VerifiedTalmud.Catalog
/-! 5a:13. Following the prior condition of willing acceptance, model the teaching as a conditional promise. This checks its logical content without treating suffering as proof of anyone’s standing. The reading about enduring study draws on the last phrase of Isaiah. Having the first two conclusions alone leaves that third conclusion independent. -/
namespace Talmud.TheFurtherRewardInTheReadingOfIsaiah
open Catalog

def words : List String := ["ואם", "קבלם", "מה", "שכרו", "(ישעיהו", "נג,", "י)", "יראה", "זרע", "יאריך", "ימים", "ולא", "עוד", "אלא", "שתלמודו", "מתקיים", "בידו", "שנא'", "(ישעיהו", "נג,", "י)", "וחפץ", "ה'", "בידו", "יצלח"]

abbrev first1560 (children lengthened : Prop) := children ∧ lengthened
abbrev full1560 (children lengthened study : Prop) := first1560 children lengthened ∧ study

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 4).take 4 = ["(ישעיהו", "נג,", "י)", "יראה"]) else
  false

theorem textualCase (a c l s : Prop) :
    (inPassage «isaiah» = true ∧
     (words.drop 0).take 4 = ["ואם", "קבלם", "מה", "שכרו"] ∧
     (words.drop 7).take 4 = ["יראה", "זרע", "יאריך", "ימים"] ∧
     (words.drop 11).take 6 = ["ולא", "עוד", "אלא", "שתלמודו", "מתקיים", "בידו"]) ∧
    ((a → full1560 c l s) → a → first1560 c l ∧ s) := by
  refine ⟨by decide, ?_⟩
  intro h ha
  exact h ha

theorem consequence (c l s : Prop) :
    (inPassage «isaiah» = true ∧
     (words.drop 7).take 4 = ["יראה", "זרע", "יאריך", "ימים"] ∧
     (words.drop 14).take 3 = ["שתלמודו", "מתקיים", "בידו"] ∧
     (words.drop 21).take 4 = ["וחפץ", "ה'", "בידו", "יצלח"]) ∧
    (first1560 c l → (full1560 c l s ↔ s)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨fun x => x.2, fun hs => ⟨h,hs⟩⟩

end Talmud.TheFurtherRewardInTheReadingOfIsaiah
