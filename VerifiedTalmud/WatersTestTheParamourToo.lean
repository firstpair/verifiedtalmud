import VerifiedTalmud.Catalog
/-! 28a:13–14. The flags mark the suspected wife and the paramour. Rabbi holds the waters test the paramour as they test her, and the Gemara asks for his source. Rabbi is Rabbi Yehuda HaNasi. “To make the belly swell and the thigh fall” refers to the paramour’s belly and thigh, since hers are named separately. -/
namespace Talmud.WatersTestTheParamourToo
open Catalog

def paragraph13 : List String := ["ורבי", "כשם", "שהמים", "בודקין", "אותה", "כך", "בודקין", "אותו", "מנא", "ליה"]
def paragraph14 : List String := ["נפקא", "ליה", "מדתני'", "(במדבר", "ה,", "כב)", "לצבות", "בטן", "ולנפיל", "ירך", "בטנו", "ויריכו", "של", "בועל", "אתה", "אומר", "בטנו", "ויריכו", "של", "בועל", "או", "אינו", "אלא", "בטנה", "ויריכה", "של", "נבעלת", "כשהוא", "אומר", "וצבתה", "בטנה", "ונפלה", "יריכה", "הרי", "בטנה", "ויריכה", "של", "נבעלת", "אמור", "ומה", "אני", "מקיים", "לצבות", "בטן", "ולנפיל", "ירך", "בטנו", "ויריכו", "של", "בועל"]

def words : List String := paragraph13 ++ paragraph14
abbrev tested (wife paramour : Bool) : Bool := wife || paramour

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 0).take 1 = ["ורבי"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 1).take 7 = ["כשם", "שהמים", "בודקין", "אותה", "כך", "בודקין", "אותו"]) ∧
    (tested true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 20).take 4 = ["בטנו", "ויריכו", "של", "בועל"]) ∧
    (tested w true = true ∧ tested false false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WatersTestTheParamourToo
