import VerifiedTalmud.Catalog
/-! 66b:6. Abaye locates the maxim reported by Rav Yosef from Shmuel in a comparison of plural component units. Apply the same plural test to houses feeding a courtyard and courtyards feeding an alley. Model an attempt to rule out an extension by the wording alone. Under the restricted scope recalled by Abaye this argument ceases to apply to renunciation. The rule for the nested case still needs its own evidence. -/
namespace Talmud.TheScopeOfShmuelsMishnaRule
open Catalog

def words : List String := ["אמר", "ליה", "כי", "אמרת", "לן", "אין", "לנו", "בעירובין", "אלא", "כלשון", "משנתנו", "אהא", "אמרת", "לן", "שהמבוי", "לחצירות", "כחצר", "לבתים"]
def context66bp2 : List String := ["אמר", "רב", "יוסף", "לא", "שמיע", "לי", "הא", "שמעתא", "אמר", "ליה", "אביי", "את", "אמרת", "ניהלן", "ואהא", "אמרת", "ניהלן", "דאמר", "שמואל", "אין", "ביטול", "רשות", "מחצר", "לחצר"]
def context66bp5 : List String := ["א\"ל", "אנא", "אמינא", "משמיה", "דשמואל", "הכי", "והאמר", "שמואל", "אין", "לנו", "בעירובין", "אלא", "כלשון", "משנתנו", "אנשי", "חצר", "ולא", "אנשי", "חצירות"]
def context66bp4 : List String := ["ואמרת", "לן", "עלה", "כי", "אמר", "שמואל", "אין", "ביטול", "רשות", "מחצר", "לחצר", "לא", "אמרן", "אלא", "שתי", "חצירות", "ופתח", "אחד", "ביניהן", "אבל", "זו", "לפנים", "מזו", "מתוך", "שאוסרין", "זה", "על", "זה", "מבטלין"]


def comparable (adjacentLevels : Bool) (units : Nat) := adjacentLevels && decide (1 < units)
def excluded (globalRule renunciation : Bool) := globalRule || !renunciation

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((context66bp2.drop 0).take 3 = ["אמר", "רב", "יוסף"]) else
  if p = «abaye» then decide ((context66bp2.drop 8).take 3 = ["אמר", "ליה", "אביי"]) else
  if p = «shmuel-(amora)» then decide ((context66bp5.drop 6).take 2 = ["והאמר", "שמואל"]) else
  false

theorem levels (h c : Nat) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 4 = ["שהמבוי", "לחצירות", "כחצר", "לבתים"]) ∧
    ((comparable true h = true ∧ comparable true c = true) ↔ 2 ≤ h ∧ 2 ≤ c) := by
  refine ⟨by decide, ?_⟩
  simp [comparable] <;> omega

theorem scope (r : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context66bp4.drop 19).take 4 = ["אבל", "זו", "לפנים", "מזו"] ∧
     (words.drop 5).take 9 = ["אין", "לנו", "בעירובין", "אלא", "כלשון", "משנתנו", "אהא", "אמרת", "לן"]) ∧
    (excluded true r ≠ excluded false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheScopeOfShmuelsMishnaRule
