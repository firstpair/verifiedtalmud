import VerifiedTalmud.Catalog
/-! 17a:11–12. The first flag marks the cave of the pious, the second that the dead man had sinned only in private. The cave of the pious refused him whatever the second flag; the cave of the judges accepted him. The Gemara answers that he acted as Rabbi Il’ai (the Tanna of the baraita) teaches: one overcome by his inclination goes where he is unknown and does not desecrate the Name in public. Without that privacy the model gives no acceptance. -/
namespace Talmud.CaveOfJudgesAcceptsTheHiddenSinner
open Catalog

def paragraph11 : List String := ["אתא", "זיבורא", "וטרקיה", "אאמתיה", "ושכיב", "עיילוהו", "למערתא", "דחסידי", "ולא", "קיבלוהו", "עיילוהו", "למערתא", "דדייני", "וקיבלוהו"]
def paragraph12 : List String := ["מ\"ט", "דעבד", "כר'", "אילעאי", "דתניא", "ר'", "אילעאי", "אומר", "אם", "רואה", "אדם", "שיצרו", "מתגבר", "עליו", "ילך", "למקום", "שאין", "מכירין", "אותו", "וילבש", "שחורים", "ויתעטף", "שחורים", "ויעשה", "מה", "שלבו", "חפץ", "ואל", "יחלל", "שם", "שמים", "בפרהסיא"]

def words : List String := paragraph11 ++ paragraph12
abbrev acceptedIn (piousCave sinnedOnlyInPrivate : Bool) : Bool := !piousCave && sinnedOnlyInPrivate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ilai-(i)» then decide ((words.drop 19).take 3 = ["ר'", "אילעאי", "אומר"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 5).take 5 = ["עיילוהו", "למערתא", "דחסידי", "ולא", "קיבלוהו"]) ∧
    (acceptedIn true p = false ∧ acceptedIn false true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-ilai-(i)» = true ∧
     (words.drop 28).take 5 = ["ילך", "למקום", "שאין", "מכירין", "אותו"]) ∧
    (acceptedIn c false = false ∧ acceptedIn false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CaveOfJudgesAcceptsTheHiddenSinner
