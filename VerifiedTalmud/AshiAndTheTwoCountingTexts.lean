import VerifiedTalmud.Catalog
/-! 22b:2–3. Count the first text as independent support for indirect counting only on the non-place reading. The objection then matters precisely if the substitute proof from the lambs is unavailable. In this two-proof reconstruction, having support under both interpretations of Bezek is equivalent to having the second proof. -/
namespace Talmud.AshiAndTheTwoCountingTexts
open Catalog

def paragraph2 : List String := ["ואם", "היו", "שניהן", "שוין", "הממונה", "אומר", "להם", "הצביעו", "וכו'", "תנא", "הוציאו", "אצבעותיכם", "למנין", "ונימנינהו", "לדידהו", "מסייע", "ליה", "לרבי", "יצחק", "דאמר", "רבי", "יצחק", "אסור", "למנות", "את", "ישראל", "אפילו", "לדבר", "מצוה", "דכתיב", "(שמואל", "א", "יא,", "ח)", "ויפקדם", "בבזק"]
def paragraph3 : List String := ["מתקיף", "לה", "רב", "אשי", "ממאי", "דהאי", "בזק", "לישנא", "דמיבזק", "הוא", "ודילמא", "שמא", "דמתא", "הוא", "כדכתיב", "(שופטים", "א,", "ה)", "וימצאו", "אדוני", "בזק", "אלא", "מהכא", "(שמואל", "א", "טו,", "ד)", "וישמע", "שאול", "את", "העם", "ויפקדם", "בטלאים"]

def words : List String := paragraph2 ++ paragraph3
def evidence (place lambs : Bool) := !place || lambs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 20).take 2 = ["רבי", "יצחק"]) else
  if p = «rav-ashi» then decide ((words.drop 38).take 2 = ["רב", "אשי"]) else
  if p = «king-saul» then decide ((words.drop 64).take 1 = ["שאול"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 34).take 2 = ["ויפקדם", "בבזק"] ∧
     (words.drop 46).take 4 = ["ודילמא", "שמא", "דמתא", "הוא"] ∧
     (words.drop 67).take 2 = ["ויפקדם", "בטלאים"]) ∧
    (evidence true l ≠ evidence false l ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 22).take 4 = ["אסור", "למנות", "את", "ישראל"] ∧
     (words.drop 54).take 3 = ["וימצאו", "אדוני", "בזק"] ∧
     (words.drop 57).take 2 = ["אלא", "מהכא"]) ∧
    ((evidence false l = true ∧ evidence true l = true) ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AshiAndTheTwoCountingTexts
