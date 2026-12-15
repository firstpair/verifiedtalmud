import VerifiedTalmud.Catalog
/-! 138b:11–14. Use one and two for the two proposed degrees and zero for purity. Model just the single transmission from the oven to the loaf in this example. -/
namespace Talmud.TheLoafAndTheOvensDegree
open Catalog

def paragraph11 : List String := ["דבר", "ה'", "זו", "הלכה", "דבר", "ה'", "זה", "הקץ", "דבר", "ה'", "זו", "נבואה"]
def paragraph12 : List String := ["ומאי", "ישוטטו", "לבקש", "את", "דבר", "ה'", "אמרו", "עתידה", "אשה", "שתטול", "ככר", "של", "תרומה", "ותחזור", "בבתי", "כנסיות", "ובבתי", "מדרשות", "לידע", "אם", "טמאה", "היא", "ואם", "טהורה", "היא", "ואין", "מבין"]
def paragraph13 : List String := ["אם", "טהורה", "היא", "ואם", "טמאה", "היא", "בהדיא", "כתיב", "ביה", "(ויקרא", "יא,", "לד)", "מכל", "האוכל", "אשר", "יאכל", "אלא", "לידע", "אם", "ראשונה", "היא", "ואם", "שניה", "היא", "ואין", "מבין"]
def paragraph14 : List String := ["הא", "נמי", "מתניתין", "היא", "כדתנן", "השרץ", "שנמצא", "בתנור", "הפת", "שבתוכו", "שניה", "שהתנור", "תחילה"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
abbrev impure (degree : Nat) : Prop := 0 < degree
abbrev nextDegree (oven : Nat) := oven + 1

theorem textualCase  :
    ((words.drop 30).take 7 = ["לידע", "אם", "טמאה", "היא", "ואם", "טהורה", "היא"] ∧
     (words.drop 55).take 8 = ["אלא", "לידע", "אם", "ראשונה", "היא", "ואם", "שניה", "היא"]) ∧
    (impure 1 ∧ impure 2 ∧ (1 : Nat) ≠ 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    ((words.drop 70).take 8 = ["השרץ", "שנמצא", "בתנור", "הפת", "שבתוכו", "שניה", "שהתנור", "תחילה"]) ∧
    (nextDegree n = 2 ↔ n = 1) := by
  refine ⟨by decide, ?_⟩
  unfold nextDegree
  omega

end Talmud.TheLoafAndTheOvensDegree
