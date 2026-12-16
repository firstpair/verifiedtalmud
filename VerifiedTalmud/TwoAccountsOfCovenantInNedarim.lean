import VerifiedTalmud.Catalog
/-! 32a:6. The first compares the commandment with all the commandments of the Torah. The same four-word introduction recurs before the claim about heaven and earth. Model the stated dependence of the world on the covenant. The contrapositive requires the covenant given the world’s continued existence. -/
namespace Talmud.TwoAccountsOfCovenantInNedarim
open Catalog

def words : List String := ["דבר", "אחר", "גדולה", "מילה", "ששקולה", "כנגד", "כל", "המצוות", "שבתורה", "שנאמר", "כי", "על", "פי", "הדברים", "האלה", "וגו'", "(שמות", "לד,", "כז)", "דבר", "אחר", "גדולה", "מילה", "שאילמלא", "מילה", "לא", "נתקיימו", "שמים", "וארץ", "שנאמר", "אם", "לא", "בריתי", "יומם", "ולילה", "וגו'", "(ירמיהו", "לג,", "כה)"]

abbrev refrain181 := ["דבר","אחר","גדולה","מילה"]
abbrev necessary181 (covenant world : Bool) := covenant = false → world = false

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 36).take 1 = ["(ירמיהו"]) else
  false

theorem textualCase  :
    (inPassage «jeremiah» = true ∧
     (words.drop 0).take 9 = ["דבר", "אחר", "גדולה", "מילה", "ששקולה", "כנגד", "כל", "המצוות", "שבתורה"] ∧
     (words.drop 19).take 10 = ["דבר", "אחר", "גדולה", "מילה", "שאילמלא", "מילה", "לא", "נתקיימו", "שמים", "וארץ"]) ∧
    (words.take 4 = refrain181 ∧ (words.drop 19).take 4 = refrain181) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c w : Bool) :
    (inPassage «jeremiah» = true ∧
     (words.drop 30).take 5 = ["אם", "לא", "בריתי", "יומם", "ולילה"] ∧
     (words.drop 36).take 3 = ["(ירמיהו", "לג,", "כה)"]) ∧
    (necessary181 c w ↔ (w = true → c = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases w <;> decide

end Talmud.TwoAccountsOfCovenantInNedarim
