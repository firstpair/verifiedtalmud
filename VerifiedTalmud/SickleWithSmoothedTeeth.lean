import VerifiedTalmud.Catalog
/-! 18a:9–10. The first flag marks the view of Beit Hillel, who deem slaughter in the forward direction valid; the second marks a sickle whose teeth were smoothed, which is like a knife for everyone. Rabbi Ḥiyya bar Abba reports in Rabbi Yoḥanan’s name, and Rav Ashi supports it from the mishna’s wording. The first flag marks the question of purity from carcass impurity, the second the question of eating: only purity is granted. -/
namespace Talmud.SickleWithSmoothedTeeth
open Catalog

def paragraph9 : List String := ["מתני׳", "השוחט", "במגל", "קציר", "בדרך", "הליכתה", "ב\"ש", "פוסלין", "וב\"ה", "מכשירין", "ואם", "החליקו", "שיניה", "הרי", "היא", "כסכין:"]
def paragraph10 : List String := ["גמ׳", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "אף", "כשהכשירו", "ב\"ה", "לא", "הכשירו", "אלא", "לטהרה", "מידי", "נבילה", "אבל", "באכילה", "אסורה", "א\"ר", "אשי", "דיקא", "נמי", "דקתני", "ב\"ש", "פוסלין", "וב\"ה", "מכשירין", "ולא", "קתני", "ב\"ש", "אוסרין", "וב\"ה", "מתירין", "וליטעמיך", "ליתני", "ב\"ש", "מטמאין", "וב\"ה", "מטהרין", "אלא", "פוסלין", "ומכשירין", "ואוסרין", "ומתירין", "חדא", "מילתא", "היא:"]

def words : List String := paragraph9 ++ paragraph10
abbrev sickleValid (hillel smoothed : Bool) : Bool := hillel || smoothed
abbrev permittedAfter (purityOnly eating : Bool) : Bool := purityOnly && !eating

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 18).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 1 = ["יוחנן"]) else
  if p = «rav-ashi» then decide ((words.drop 36).take 1 = ["אשי"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 10).take 5 = ["ואם", "החליקו", "שיניה", "הרי", "היא"]) ∧
    (sickleValid h true = true ∧ sickleValid false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 26).take 9 = ["לא", "הכשירו", "אלא", "לטהרה", "מידי", "נבילה", "אבל", "באכילה", "אסורה"]) ∧
    (permittedAfter true false = true ∧ permittedAfter p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.SickleWithSmoothedTeeth
