import VerifiedTalmud.Catalog
/-! 29a:3–4. The first flag marks one who let blood, the second that he then ate one of the forbidden foods (milk, cheese, onions or cress). Abaye prescribes a quarter-log of vinegar mixed with a quarter-log of wine in that case. The first flag marks Shabbat, the second the treatment of the unkali, which Rabbi Abba explains as the rib edge near the heart. Rabbi Yehoshua ben Levi permits lifting it on Shabbat. -/
namespace Talmud.AfterBloodlettingAndTheUnkali
open Catalog

def paragraph3 : List String := ["ת\"ר", "המקיז", "דם", "לא", "יאכל", "חגב\"ש", "לא", "חלב", "ולא", "גבינה", "ולא", "בצלים", "ולא", "שחלים", "אם", "אכל", "אמר", "אביי", "נייתי", "רביעתא", "דחלא", "ורביעתא", "דחמרא", "ונערבבינהו", "בהדי", "הדדי", "ונישתי", "וכי", "מפנה", "לא", "מפנה", "אלא", "למזרחה", "של", "עיר", "משום", "דקשה", "ריחא"]
def paragraph4 : List String := ["א\"ר", "יהושע", "בן", "לוי", "מעלין", "אונקלי", "בשבת", "מאי", "אונקלי", "אמר", "רבי", "אבא", "איסתומכא", "דליבא", "מאי", "אסותא", "מייתי", "כמונא", "כרוייא", "וניניא", "ואגדנא", "וציתרי", "ואבדתא"]

def words : List String := paragraph3 ++ paragraph4
abbrev needsRemedy (letBlood ateForbidden : Bool) := letBlood && ateForbidden
abbrev mayTreat (shabbat unkali : Bool) := !shabbat || unkali

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 16).take 3 = ["אמר", "אביי", "נייתי"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 38).take 4 = ["א\"ר", "יהושע", "בן", "לוי"]) else
  if p = «rabbi-abba» then decide ((words.drop 47).take 3 = ["אמר", "רבי", "אבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 19).take 4 = ["רביעתא", "דחלא", "ורביעתא", "דחמרא"]) ∧
    (needsRemedy true true = true ∧ needsRemedy l false = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (u : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-abba» = true ∧
     (words.drop 42).take 3 = ["מעלין", "אונקלי", "בשבת"]) ∧
    (mayTreat true true = true ∧ mayTreat false u = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.AfterBloodlettingAndTheUnkali
