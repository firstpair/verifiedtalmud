import VerifiedTalmud.Catalog
/-! 99a:1–2. The clasps are compared to stars. The separate comparison of skill orders the upper curtains above the lower. Rabbi Nehemya describes the technique. Ranks encode order alone. Rabbi Nehemya describes rinsing and spinning on the goats. If these two tasks alone add to the common baseline, at least one must add difficulty. -/
namespace Talmud.CurtainLayersAndSpinningSkill
open Catalog

def paragraph1 : List String := ["ונראין", "קרסין", "בלולאות", "ככוכבים", "ברקיע"]
def paragraph2 : List String := ["ת\"ר", "יריעות", "התחתונות", "של", "תכלת", "ושל", "ארגמן", "ושל", "תולעת", "שני", "ושל", "שש", "ועליונות", "של", "מעשה", "עזים", "וגדולה", "חכמה", "שנאמרה", "בעליונות", "יותר", "ממה", "שנאמרה", "בתחתונות", "דאילו", "בתחתונות", "כתיב", "(שמות", "לה,", "כה)", "וכל", "אשה", "חכמת", "לב", "בידיה", "טוו", "ואילו", "בעליונות", "כתיב", "(שמות", "לה,", "כו)", "וכל", "הנשים", "אשר", "נשא", "לבן", "אותנה", "בחכמה", "טוו", "את", "העזים", "ותניא", "משום", "ר'", "נחמיה", "שטוף", "בעזים", "וטווי", "מן", "העזים:"]

def words : List String := paragraph1 ++ paragraph2
abbrev craft2087 (lower upper : Nat) := lower < upper

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 59).take 2 = ["ר'", "נחמיה"]) else
  false

theorem textualCase (l u r : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 0).take 5 = ["ונראין", "קרסין", "בלולאות", "ככוכבים", "ברקיע"] ∧
     (words.drop 21).take 8 = ["וגדולה", "חכמה", "שנאמרה", "בעליונות", "יותר", "ממה", "שנאמרה", "בתחתונות"]) ∧
    (craft2087 l u → ¬ (u ≤ r ∧ r ≤ l)) := by
  refine ⟨by decide, ?_⟩
  unfold craft2087
  omega

theorem consequence (l r s : Nat) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 61).take 5 = ["שטוף", "בעזים", "וטווי", "מן", "העזים:"]) ∧
    (craft2087 l (l+r+s) ↔ 0 < r ∨ 0 < s) := by
  refine ⟨by decide, ?_⟩
  unfold craft2087
  omega

end Talmud.CurtainLayersAndSpinningSkill
