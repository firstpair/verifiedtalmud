import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 21b:8–10. Fire that eats but does not drink, that drinks but does not eat (fever), that does both (Elijah’s), that eats wet as dry (the altar arrangement), fire that repels fire (Gabriel’s) and fire that consumes fire (the Divine Presence): six. The first flag marks smoke leaning north, the second leaning south; northward smoke signals plentiful rain and cheap rotting produce, which gladdens the poor. -/
namespace Talmud.SixFiresAndTheSmoke
open Catalog

def paragraph8 : List String := ["ת\"ר", "שש", "אשות", "הן", "יש", "אוכלת", "ואינה", "שותה", "ויש", "שותה", "ואינה", "אוכלת", "ויש", "אוכלת", "ושותה", "ויש", "אוכלת", "לחין", "כיבשין", "ויש", "אש", "דוחה", "אש", "ויש", "אש", "אוכלת", "אש"]
def paragraph9 : List String := ["יש", "אש", "אוכלת", "ואינה", "שותה", "הא", "דידן", "שותה", "ואינה", "אוכלת", "דחולין", "אוכלת", "ושותה", "דאליהו", "דכתיב", "(מלכים", "א", "יח,", "לח)", "ואת", "המים", "אשר", "בתעלה", "לחכה", "אוכלת", "לחין", "כיבשין", "דמערכה", "יש", "אש", "דוחה", "אש", "דגבריאל", "ויש", "אש", "אוכלת", "אש", "דשכינה", "דאמר", "מר", "הושיט", "אצבעו", "ביניהם", "ושרפן"]
def paragraph10 : List String := ["ועשן", "המערכה", "אפילו", "כל", "הרוחות", "שבעולם", "אין", "מזיזות", "אותו", "ממקומו", "והאמר", "ר'", "יצחק", "בר", "אבדימי", "במוצאי", "יו\"ט", "האחרון", "של", "חג", "הכל", "צופין", "לעשן", "המערכה", "נוטה", "כלפי", "צפון", "עניים", "שמחין", "ובעלי", "בתים", "עצבין", "מפני", "שגשמי", "שנה", "מרובין", "ופירותיהן", "מרקיבין", "נטה", "כלפי", "דרום", "עניים", "עצבין", "ובעלי", "בתים", "שמחין", "מפני", "שגשמי", "שנה", "מועטין", "ופירותיהן", "משתמרין"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev kindsOfFire (solidsOnly liquidsOnly both wetAsDry repels consumesFire : Nat) : Nat := solidsOnly + liquidsOnly + both + wetAsDry + repels + consumesFire
abbrev poorGlad (towardNorth towardSouth : Bool) := towardNorth && !towardSouth

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 40).take 1 = ["דאליהו"]) else
  if p = «gabriel» then decide ((words.drop 59).take 1 = ["דגבריאל"]) else
  if p = «rav-yitzhak-b-avudimi» then decide ((words.drop 82).take 4 = ["ר'", "יצחק", "בר", "אבדימי"]) else
  false

theorem textualCase  :
    (inPassage «elijah» = true ∧
     inPassage «gabriel» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 1).take 3 = ["שש", "אשות", "הן"]) ∧
    (kindsOfFire 1 1 1 1 1 1 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «elijah» = true ∧
     inPassage «gabriel» = true ∧
     inPassage «rav-yitzhak-b-avudimi» = true ∧
     (words.drop 95).take 5 = ["נוטה", "כלפי", "צפון", "עניים", "שמחין"]) ∧
    (poorGlad true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SixFiresAndTheSmoke
