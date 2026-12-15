import VerifiedTalmud.Catalog
/-! 19a:4–5. The first flag marks that they are in Gehenna, the second that they weep their tears like a spring. Weeping there, they justify the judgment upon themselves. Well have You judged, well acquitted, well convicted, and well prepared Gehenna for the wicked: four. -/
namespace Talmud.ValleyOfWeepingJustifiesTheJudgment
open Catalog

def paragraph4 : List String := ["היינו", "דא\"ר", "יהושע", "בן", "לוי", "מאי", "דכתיב", "(תהלים", "פד,", "ז)", "עוברי", "בעמק", "הבכא", "מעין", "ישיתוהו", "גם", "ברכות", "יעטה", "מורה"]
def paragraph5 : List String := ["עוברי", "אלו", "בני", "אדם", "שעוברין", "על", "רצונו", "של", "הקב\"ה", "עמק", "שמעמיקין", "להם", "גיהנם", "הבכא", "שבוכין", "ומורידין", "דמעות", "כמעיין", "של", "שיתין", "גם", "ברכות", "יעטה", "מורה", "שמצדיקין", "עליהם", "את", "הדין", "ואומרים", "לפניו", "רבונו", "של", "עולם", "יפה", "דנת", "יפה", "זכית", "יפה", "חייבת", "ויפה", "תקנת", "גיהנם", "לרשעים", "גן", "עדן", "לצדיקים"]

def words : List String := paragraph4 ++ paragraph5
abbrev justify (inGehenna weeping : Bool) : Bool := inGehenna && weeping
abbrev praises (judged acquitted convicted prepared : Bool) : Nat := (if judged then 1 else 0) + (if acquitted then 1 else 0) + (if convicted then 1 else 0) + (if prepared then 1 else 0)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 2).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 43).take 4 = ["שמצדיקין", "עליהם", "את", "הדין"]) ∧
    (justify true w = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (n : Nat) :
    (inPassage «rabbi-yehoshua-b-levi» = true ∧
     (words.drop 52).take 6 = ["יפה", "דנת", "יפה", "זכית", "יפה", "חייבת"]) ∧
    (n = praises true true true true → n = 4) := by
  refine ⟨by decide, ?_⟩
  intro e
  subst e
  decide

end Talmud.ValleyOfWeepingJustifiesTheJudgment
