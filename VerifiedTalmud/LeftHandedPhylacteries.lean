import VerifiedTalmud.Catalog
/-! 37a:3–5. Rav Ashi reads yadkha with a heh as the weak hand. The first flag marks a left-handed person, the second one who uses both hands equally; a right-handed person dons them on the left, whatever the second flag says. A left-handed person dons them on his right, his weak arm. Abaye reconciles the baraita that says the left arm by applying it to one who uses both hands equally. -/
namespace Talmud.LeftHandedPhylacteries
open Catalog

def paragraph3 : List String := ["רב", "אשי", "אמר", "מידכה", "כתיב", "בה\"י", "כהה", "א\"ל", "ר'", "אבא", "לרב", "אשי", "ואימא", "ידך", "שבכח", "א\"ל", "מי", "כתיב", "בחי\"ת"]
def paragraph4 : List String := ["כתנאי", "ידכה", "בה\"י", "זו", "שמאל", "אחרים", "אומרים", "ידך", "לרבות", "את", "הגידם", "תניא", "אידך", "אין", "לו", "זרוע", "פטור", "מן", "התפילין", "אחרים", "אומר", "ידכה", "לרבות", "את", "הגידם"]
def paragraph5 : List String := ["ת\"ר", "אטר", "מניח", "תפילין", "בימינו", "שהוא", "שמאלו", "והתניא", "מניח", "בשמאלו", "שהוא", "שמאלו", "של", "כל", "אדם", "אמר", "אביי", "כי", "תניא", "ההיא", "בשולט", "בשתי", "ידיו"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev donsOnRight (leftHanded ambidextrous : Bool) : Bool := leftHanded && !ambidextrous

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «abaye» then decide ((words.drop 59).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 4 = ["רב", "אשי", "אמר", "מידכה"]) ∧
    (donsOnRight false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 45).take 6 = ["אטר", "מניח", "תפילין", "בימינו", "שהוא", "שמאלו"]) ∧
    (donsOnRight true false = true ∧ donsOnRight true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeftHandedPhylacteries
