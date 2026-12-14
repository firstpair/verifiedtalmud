import VerifiedTalmud.Catalog
/-! 57a:9–10. The baraita announces four cries: two of expulsion in ¶9 (the sons of Eli, and Issachar of Kefar Barkai) and two of welcome in ¶10. The definition adds the two pairs. The first flag marks a righteous priest and the second a violent family. Yishmael ben Piakhi was welcomed though his family was violent. The catalog spells him ישמעאל בן פיאבי; the reading פיאכי is taken as the same name. Yoḥanan ben Narbai and his teacher Pinkai have no catalog entry. -/
namespace Talmud.CourtyardCriesWelcomeAndExpel
open Catalog

def paragraph9 : List String := ["תנו", "רבנן", "ארבע", "צווחות", "צוחה", "עזרה", "ראשונה", "צאו", "מכאן", "בני", "עלי", "שטימאו", "היכל", "ה'", "ועוד", "צווחה", "צא", "מיכן", "יששכר", "איש", "כפר", "ברקאי", "שמכבד", "את", "עצמו", "ומחלל", "קדשי", "שמים", "דהוה", "כריך", "ידיה", "בשיראי", "ועביד", "עבודה"]
def paragraph10 : List String := ["ועוד", "צווחה", "העזרה", "שאו", "שערים", "ראשיכם", "ויכנס", "ישמעאל", "בן", "פיאכי", "תלמידו", "של", "פנחס", "וישמש", "בכהונה", "גדולה", "ועוד", "צווחה", "העזרה", "שאו", "שערים", "ראשיכם", "ויכנס", "יוחנן", "בן", "נרבאי", "תלמידו", "של", "פנקאי", "וימלא", "כריסו", "מקדשי", "שמים"]

def words : List String := paragraph9 ++ paragraph10
abbrev cries (first second : Nat) : Nat := first + second
abbrev fitToServe (righteous violentFamily : Bool) := righteous

def inPassage (p : Person) : Bool :=
  if p = «issachar-the-man-of-kfar-barkai» then decide ((words.drop 18).take 4 = ["יששכר", "איש", "כפר", "ברקאי"]) else
  if p = «yishmael-ben-pavi» then decide ((words.drop 41).take 3 = ["ישמעאל", "בן", "פיאכי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «issachar-the-man-of-kfar-barkai» = true ∧
     inPassage «yishmael-ben-pavi» = true ∧
     (words.drop 2).take 4 = ["ארבע", "צווחות", "צוחה", "עזרה"]) ∧
    (cries 2 2 = 4 ∧ cries a b = cries b a) := by
  refine ⟨by decide, ?_⟩
  unfold cries
  omega

theorem consequence (v : Bool) :
    (inPassage «issachar-the-man-of-kfar-barkai» = true ∧
     inPassage «yishmael-ben-pavi» = true ∧
     (words.drop 40).take 7 = ["ויכנס", "ישמעאל", "בן", "פיאכי", "תלמידו", "של", "פנחס"]) ∧
    (fitToServe true v = true ∧ fitToServe false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.CourtyardCriesWelcomeAndExpel
