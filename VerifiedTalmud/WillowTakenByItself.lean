import VerifiedTalmud.Catalog
/-! 44b:2–3. The flag records whether the willow is taken by itself rather than in the lulav bundle. The flag marks the first day of the festival. -/
namespace Talmud.WillowTakenByItself
open Catalog

def paragraph2 : List String := ["א\"ר", "אמי", "ערבה", "צריכה", "שיעור", "ואינה", "ניטלת", "אלא", "בפני", "עצמה", "ואין", "אדם", "יוצא", "ידי", "חובתו", "בערבה", "שבלולב", "כיון", "דאמר", "מר", "אינה", "ניטלת", "אלא", "בפני", "עצמה", "פשיטא", "דאין", "אדם", "יוצא", "בערבה", "שבלולב"]
def paragraph3 : List String := ["מהו", "דתימא", "הני", "מילי", "היכא", "דלא", "אגבהיה", "והדר", "אגבהיה", "אבל", "אגבהיה", "והדר", "אגבהיה", "אימא", "לא", "קמ\"ל", "ורב", "חסדא", "א\"ר", "יצחק", "אדם", "יוצא", "ידי", "חובתו", "בערבה", "שבלולב", "בי\"ט", "ראשון", "של", "חג"]

def words : List String := paragraph2 ++ paragraph3
abbrev fulfils (takenSeparately : Bool) := takenSeparately
abbrev withLulav (firstDay : Bool) := firstDay

def inPassage (p : Person) : Bool :=
  if p = «rabbi-ammi» then decide ((words.drop 1).take 3 = ["אמי", "ערבה", "צריכה"]) else
  if p = «rav-chisda» then decide ((words.drop 47).take 2 = ["ורב", "חסדא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 5).take 5 = ["ואינה", "ניטלת", "אלא", "בפני", "עצמה"]) ∧
    (fulfils s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rav-chisda» = true ∧
     (words.drop 11).take 6 = ["אדם", "יוצא", "ידי", "חובתו", "בערבה", "שבלולב"]) ∧
    (withLulav d = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.WillowTakenByItself
