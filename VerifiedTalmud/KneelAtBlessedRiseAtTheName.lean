import VerifiedTalmud.Catalog
/-! 12a:25–28. The first flag marks kneeling at the word Blessed and the second rising at the divine Name. Shmuel grounds the rising on the verse that God raises those bowed down. Rabba bar Ḥinena the Elder, who reports Rav’s rule in ¶24, has no catalog entry. Shmuel repeats Rav’s rule to his son: kneel at Blessed and rise at the Name. Both movements are needed; kneeling alone is not the rule. -/
namespace Talmud.KneelAtBlessedRiseAtTheName
open Catalog

def paragraph25 : List String := ["אמר", "שמואל", "מאי", "טעמא", "דרב", "דכתיב", "(תהלים", "קמו,", "ח)", "ה'", "זוקף", "כפופים"]
def paragraph26 : List String := ["מיתיבי", "(מלאכי", "ב,", "ה)", "מפני", "שמי", "נחת", "הוא"]
def paragraph27 : List String := ["מי", "כתיב", "בשמי", "מפני", "שמי", "כתיב"]
def paragraph28 : List String := ["אמר", "ליה", "שמואל", "לחייא", "בר", "רב", "בר", "אוריאן", "תא", "ואימא", "לך", "מלתא", "מעלייתא", "דאמר", "אבוך", "הכי", "אמר", "אבוך", "כשהוא", "כורע", "כורע", "בברוך", "כשהוא", "זוקף", "זוקף", "בשם."]

def words : List String := paragraph25 ++ paragraph26 ++ paragraph27 ++ paragraph28
abbrev correctBow (kneelAtBlessed riseAtName : Bool) := kneelAtBlessed && riseAtName

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 0).take 2 = ["אמר", "שמואל"]) else
  if p = «rav» then decide ((words.drop 3).take 2 = ["טעמא", "דרב"]) else
  if p = «rav-hiyya-b-rav» then decide ((words.drop 29).take 3 = ["לחייא", "בר", "רב"]) else
  false

theorem textualCase (k r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 0).take 5 = ["אמר", "שמואל", "מאי", "טעמא", "דרב"]) ∧
    (correctBow k r = true ↔ k = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav» = true ∧
     inPassage «rav-hiyya-b-rav» = true ∧
     (words.drop 44).take 7 = ["כשהוא", "כורע", "כורע", "בברוך", "כשהוא", "זוקף", "זוקף"]) ∧
    (correctBow true r = r ∧ correctBow false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.KneelAtBlessedRiseAtTheName
