import VerifiedTalmud.Catalog
/-! 86b:10–13. The passage corrects the attribution from Rabbi Yose to his son Rabbi Yishmael. A true flag means the sheets were spread on Shabbat itself. The corrected report says they were found already spread. -/
namespace Talmud.SepphorisSheetIncident
open Catalog

def paragraph10 : List String := ["ואם", "תאמר", "אותו", "מעשה", "שנעשה", "בציפורי", "על", "פי", "מי", "נעשה", "לא", "על", "פי", "רבי", "יוסי", "אלא", "על", "פי", "רבי", "ישמעאל", "בר'", "יוסי", "נעשה"]
def paragraph11 : List String := ["דכי", "אתא", "רב", "דימי", "אמר", "פעם", "אחת", "שכחו", "ולא", "הביאו", "ספר", "תורה", "מבעוד", "יום", "למחר", "פרסו", "סדין", "על", "העמודים", "והביאו", "ספר", "תורה", "וקראו", "בו"]
def paragraph12 : List String := ["פרסו", "לכתחילה", "מי", "שרי", "והא", "הכל", "מודים", "שאין", "עושין", "אהל", "עראי", "בשבת"]
def paragraph13 : List String := ["אלא", "מצאו", "סדינין", "פרוסין", "על", "העמודים", "והביאו", "ספר", "תורה", "וקראו", "בו"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev authority (viaSon : Bool) : Person := if viaSon then «rabbi-yishmael-b-yose» else «rabbi-yose-b-chalafta»
abbrev permitted (spreadOnShabbat : Bool) := !spreadOnShabbat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 10).take 5 = ["לא", "על", "פי", "רבי", "יוסי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((words.drop 19).take 3 = ["ישמעאל", "בר'", "יוסי"]) else
  if p = «rav-dimi» then decide ((words.drop 26).take 1 = ["דימי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 10).take 10 = ["לא", "על", "פי", "רבי", "יוסי", "אלא", "על", "פי", "רבי", "ישמעאל"]) ∧
    (authority true = «rabbi-yishmael-b-yose» ∧ authority true ≠ «rabbi-yose-b-chalafta») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-yishmael-b-yose» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 54).take 5 = ["שאין", "עושין", "אהל", "עראי", "בשבת"] ∧
     (words.drop 60).take 5 = ["מצאו", "סדינין", "פרוסין", "על", "העמודים"]) ∧
    (permitted s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SepphorisSheetIncident
