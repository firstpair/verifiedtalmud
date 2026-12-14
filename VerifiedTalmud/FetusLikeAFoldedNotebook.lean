import VerifiedTalmud.Catalog
/-! 30b:18–19. Its hands on its temples, its elbows on its knees, and its heels on its buttocks: three pairs. A lamp burns above its head; and one need not wonder, since a sleeper here dreams of Spain. The flags mark the lamp and nearness of the thing seen. -/
namespace Talmud.FetusLikeAFoldedNotebook
open Catalog

def paragraph18 : List String := ["דרש", "רבי", "שמלאי", "למה", "הולד", "דומה", "במעי", "אמו", "לפנקס", "שמקופל", "ומונח", "ידיו", "על", "שתי", "צדעיו", "שתי", "אציליו", "על", "ב'", "ארכובותיו", "וב'", "עקביו", "על", "ב'", "עגבותיו", "וראשו", "מונח", "לו", "בין", "ברכיו", "ופיו", "סתום", "וטבורו", "פתוח", "ואוכל", "ממה", "שאמו", "אוכלת", "ושותה", "ממה", "שאמו", "שותה", "ואינו", "מוציא", "רעי", "שמא", "יהרוג", "את", "אמו", "וכיון", "שיצא", "לאויר", "העולם", "נפתח", "הסתום", "ונסתם", "הפתוח", "שאלמלא", "כן", "אינו", "יכול", "לחיות", "אפילו", "שעה", "אחת"]
def paragraph19 : List String := ["ונר", "דלוק", "לו", "על", "ראשו", "וצופה", "ומביט", "מסוף", "העולם", "ועד", "סופו", "שנאמר", "(איוב", "כט,", "ג)", "בהלו", "נרו", "עלי", "ראשי", "לאורו", "אלך", "חשך", "ואל", "תתמה", "שהרי", "אדם", "ישן", "כאן", "ורואה", "חלום", "באספמיא"]

def words : List String := paragraph18 ++ paragraph19
abbrev pairsPlaced (hands elbows heels : Nat) : Nat := hands + elbows + heels
abbrev sees (lamp near : Bool) := lamp || near

def inPassage (p : Person) : Bool :=
  if p = «rabbi-simlai» then decide ((words.drop 0).take 3 = ["דרש", "רבי", "שמלאי"]) else
  false

theorem textualCase (a b c : Nat) :
    (inPassage «rabbi-simlai» = true ∧
     (words.drop 15).take 5 = ["שתי", "אציליו", "על", "ב'", "ארכובותיו"]) ∧
    (pairsPlaced 1 1 1 = 3 ∧ pairsPlaced a b c = c + b + a) := by
  refine ⟨by decide, ?_⟩
  unfold pairsPlaced
  omega

theorem consequence (n : Bool) :
    (inPassage «rabbi-simlai» = true ∧
     (words.drop 89).take 7 = ["שהרי", "אדם", "ישן", "כאן", "ורואה", "חלום", "באספמיא"]) ∧
    (sees true n = true ∧ sees false n = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.FetusLikeAFoldedNotebook
