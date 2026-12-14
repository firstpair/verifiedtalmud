import VerifiedTalmud.Catalog
/-! 19a:3–5. The first flag adopts the reading “any son.” On the other reading the son must be an adult like his father. The text gives nine years and a day. Majority at thirteen is assumed here and is not stated in the paragraph. -/
namespace Talmud.DesignationForAMinorSon
open Catalog

def paragraph3 : List String := ["בעי", "ריש", "לקיש", "מהו", "שמייעד", "אדם", "לבנו", "קטן", "בנו", "אמר", "רחמנא", "בנו", "כל", "דהו", "או", "דילמא", "בנו", "דומיא", "דידיה", "מה", "הוא", "גדול", "אף", "בנו", "גדול"]
def paragraph4 : List String := ["אמר", "רבי", "זירא", "תא", "שמע", "(ויקרא", "כ,", "י)", "איש", "פרט", "לקטן", "אשר", "ינאף", "את", "אשת", "איש", "פרט", "לאשת", "קטן", "ואי", "אמרת", "מייעד", "אם", "כן", "מצינו", "אישות", "לקטן"]
def paragraph5 : List String := ["ואלא", "מאי", "אינו", "מייעד", "אמאי", "קא", "ממעט", "ליה", "קרא", "תיפשוט", "מינה", "דמייעד", "אמר", "רב", "אשי", "הכא", "ביבם", "בן", "תשע", "שנים", "ויום", "אחד", "הבא", "על", "יבמתו", "עסקינן"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev designates (anySon sonAdult : Bool) := anySon || sonAdult

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rav-zera» then decide ((words.drop 26).take 2 = ["רבי", "זירא"]) else
  if p = «rav-ashi» then decide ((words.drop 65).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a g : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 11).take 14 = ["בנו", "כל", "דהו", "או", "דילמא", "בנו", "דומיא", "דידיה", "מה", "הוא", "גדול", "אף", "בנו", "גדול"]) ∧
    (designates a g = false ↔ a = false ∧ g = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases g <;> decide

theorem consequence (y m : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 68).take 9 = ["ביבם", "בן", "תשע", "שנים", "ויום", "אחד", "הבא", "על", "יבמתו"]) ∧
    (y = 9 → m = 13 → y < m ∧ m - y = 4) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.DesignationForAMinorSon
