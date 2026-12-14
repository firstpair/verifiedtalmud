import VerifiedTalmud.Catalog
/-! 46a:2–3. The flags mark reaching thirteen years and a day and understanding to whom one vows. At that age his vows stand even without that understanding. The flags mark that the time has passed and that two hairs appeared. Hairs during the time count as before the time, refuting the contrary view. -/
namespace Talmud.ThirteenAndOneDayAndTwoHairs
open Catalog

def paragraph2 : List String := ["ועוד", "מתיב", "רבי", "זירא", "(במדבר", "ו", ")", "איש", "כי", "יפליא", "לנדור", "נדר", "מה", "ת\"ל", "איש", "לרבות", "בן", "י\"ג", "שנה", "ויום", "אחד", "שאע\"פ", "שאינו", "יודע", "להפליא", "נדריו", "קיימין"]
def paragraph3 : List String := ["ה\"ד", "אי", "דלא", "אייתי", "שתי", "שערות", "קטן", "הוא", "אלא", "לאו", "דאייתי", "שתי", "שערות", "וטעמא", "דבן", "י\"ג", "ויום", "אחד", "הוא", "דהוה", "ליה", "איש", "הא", "תוך", "זמן", "כלפני", "זמן", "תיובתא"]

def words : List String := paragraph2 ++ paragraph3
abbrev vowsStand (age13 understands : Bool) : Bool := age13 || understands
abbrev adult (afterTime twoHairs : Bool) : Bool := afterTime && twoHairs

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 2).take 2 = ["רבי", "זירא"]) else
  false

theorem textualCase (u : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 21).take 6 = ["שאע\"פ", "שאינו", "יודע", "להפליא", "נדריו", "קיימין"]) ∧
    (vowsStand true u = true ∧ (vowsStand false u = true ↔ u = true)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 49).take 6 = ["הא", "תוך", "זמן", "כלפני", "זמן", "תיובתא"]) ∧
    (adult false h = false ∧ (adult true h = true ↔ h = true)) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThirteenAndOneDayAndTwoHairs
