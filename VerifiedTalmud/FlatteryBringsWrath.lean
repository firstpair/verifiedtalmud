import VerifiedTalmud.Catalog
/-! 41b:11–13. The pair gives the wrath he brings on the world (one unit for the flatterer) and whether his prayer is heard. Rabbi Elazar is the Amora Rabbi Elazar ben Pedat, as usual for the plain name in an Amoraic dictum; Job 36:13 supplies both consequences. The first flag says the person flatters, the second that the one cursing is still in the womb. Reading קוב as curse and לאום as fetus, Proverbs 24:24 says that even fetuses curse him; whether the curser is born makes no difference. -/
namespace Talmud.FlatteryBringsWrath
open Catalog

def paragraph11 : List String := ["אמר", "רבי", "אלעזר", "כל", "אדם", "שיש", "בו", "חנופה", "מביא", "אף", "לעולם", "שנא'", "(איוב", "לו,", "יג)", "וחנפי", "לב", "ישימו", "אף", "ולא", "עוד", "אלא", "שאין", "תפלתו", "נשמעת", "שנאמר", "(איוב", "לו,", "יג)", "לא", "ישועו", "כי", "אסרם"]
def paragraph12 : List String := ["סימן", "א\"ף", "עוב\"ר", "גיהנ\"ם", "ביד\"ו", "ניד\"ה", "גול\"ה"]
def paragraph13 : List String := ["ואמר", "רבי", "אלעזר", "כל", "אדם", "שיש", "בו", "חנופה", "אפילו", "עוברין", "שבמעי", "אמן", "מקללין", "אותו", "שנא'", "(משלי", "כד,", "כד)", "אומר", "לרשע", "צדיק", "אתה", "יקבוהו", "עמים", "יזעמוהו", "לאומים", "ואין", "קוב", "אלא", "קללה", "שנא'", "(במדבר", "כג,", "ח)", "לא", "קבה", "אל", "ואין", "לאום", "אלא", "עוברין", "שנא'", "(בראשית", "כה,", "כג)", "ולאום", "מלאום", "יאמץ"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev outcome (flattery : Bool) : Nat × Bool := (if flattery then 1 else 0, !flattery)
abbrev cursedBy (flattery inWomb : Bool) : Bool := flattery

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 5 = ["אמר", "רבי", "אלעזר", "כל", "אדם"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 19).take 6 = ["ולא", "עוד", "אלא", "שאין", "תפלתו", "נשמעת"]) ∧
    (outcome true = (1, false) ∧ outcome false = (0, true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 48).take 6 = ["אפילו", "עוברין", "שבמעי", "אמן", "מקללין", "אותו"]) ∧
    (cursedBy true w = true ∧ cursedBy false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.FlatteryBringsWrath
