import VerifiedTalmud.Catalog
/-! 47b:5–7. The first flag marks the view that slaughter sanctifies the portions, the second that they left the courtyard before the blood was sprinkled. Following Rabbi (Yehuda HaNasi), slaughter sanctifies them, so leaving disqualifies them. Rabbi Eliezer of the mishna is Rabbi Eliezer ben Hyrcanus. He follows Rabbi Elazar son of Rabbi Shimon: slaughter does not sanctify them, so they are not disqualified by leaving and the sprinkling still applies to them once returned. -/
namespace Talmud.SacrificialPortionsThatLeftEarly
open Catalog

def paragraph5 : List String := ["מתקיף", "לה", "רב", "פפא", "וממאי", "דכי", "איתנהו", "אבראי", "פליגי"]
def paragraph6 : List String := ["דילמא", "בדאיתנהו", "אבראי", "דכ\"ע", "לא", "פליגי", "דאין", "זריקה", "מועלת", "ליוצא", "ובהדר", "עיילינהו", "פליגי", "דרבי", "אליעזר", "סבר", "לה", "כרבי", "דאמר", "שחיטה", "מקדשא", "ואיפסלו", "להו", "ביוצא"]
def paragraph7 : List String := ["ור\"ע", "כר'", "אלעזר", "בר'", "שמעון", "דאמר", "שחיטה", "לא", "מקדשא", "ולא", "מיפסלי", "ביוצא"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev disqualifiedByLeaving (slaughterSanctifies leftBeforeSprinkling : Bool) : Bool := slaughterSanctifies && leftBeforeSprinkling

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 22).take 2 = ["דרבי", "אליעזר"]) else
  if p = «rabi» then decide ((words.drop 26).take 1 = ["כרבי"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 34).take 4 = ["כר'", "אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 22).take 8 = ["דרבי", "אליעזר", "סבר", "לה", "כרבי", "דאמר", "שחיטה", "מקדשא"]) ∧
    (disqualifiedByLeaving true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 38).take 7 = ["דאמר", "שחיטה", "לא", "מקדשא", "ולא", "מיפסלי", "ביוצא"]) ∧
    (disqualifiedByLeaving false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.SacrificialPortionsThatLeftEarly
