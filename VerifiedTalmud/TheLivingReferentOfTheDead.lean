import VerifiedTalmud.Catalog
/-! 18b:3. Represent the extension in this reading by including the wicked among those called dead even while alive. The question presupposes a living subject. In this model only the wicked already have the same designation before death. -/
namespace Talmud.TheLivingReferentOfTheDead
open Catalog

def words : List String := ["והמתים", "אינם", "יודעים", "מאומה", "אלו", "רשעים", "שבחייהן", "קרויין", "מתים", "שנאמר", "(יחזקאל", "כא,", "ל)", "ואתה", "חלל", "רשע", "נשיא", "ישראל", "ואי", "בעית", "אימא", "מהכא", "(דברים", "יז,", "ו)", "על", "פי", "שנים", "עדים", "או", "(על", "פי)", "שלשה", "עדים", "יומת", "המת", "חי", "הוא", "אלא", "המת", "מעיקרא:"]

abbrev calledDead78 (living wicked : Bool) := !living || wicked

def inPassage (p : Person) : Bool :=
  if p = «ezekiel» then decide ((words.drop 10).take 1 = ["(יחזקאל"]) else
  false

theorem textualCase (l w : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 4).take 5 = ["אלו", "רשעים", "שבחייהן", "קרויין", "מתים"] ∧
     (words.drop 13).take 5 = ["ואתה", "חלל", "רשע", "נשיא", "ישראל"]) ∧
    (calledDead78 l w = true ∧ l = true ↔ l = true ∧ w = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «ezekiel» = true ∧
     (words.drop 34).take 7 = ["יומת", "המת", "חי", "הוא", "אלא", "המת", "מעיקרא:"]) ∧
    (calledDead78 true w = calledDead78 false w ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.TheLivingReferentOfTheDead
