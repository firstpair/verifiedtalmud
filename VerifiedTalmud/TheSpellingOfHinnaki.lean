import VerifiedTalmud.Catalog
/-! 17a:12–14. Restrict the context to an amplifier or a restrictor. The letter follows the neighboring expression. Compare the rejected inference with Rabbi Tanhum’s alternative reading of the spelling alongside the next verse. -/
namespace Talmud.TheSpellingOfHinnaki
open Catalog

def paragraph12 : List String := ["ה\"י", "דגביה", "דריבויא", "ריבויא", "היא", "ה\"י", "דגביה", "דמיעוטא", "מיעוטא"]
def paragraph13 : List String := ["והא", "לית", "ליה", "לר\"מ", "מכלל", "לאו", "אתה", "שומע", "הן"]
def paragraph14 : List String := ["אמר", "רבי", "תנחום", "(במדבר", "ה,", "יט)", "הנקי", "כתיב"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev amplifies (nearAmplifier : Bool) := nearAmplifier
abbrev curseAvailable (inferOpposite alternateReading : Bool) := inferOpposite || alternateReading

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 12).take 1 = ["לר\"מ"]) else
  if p = «rabbi-tanchum» then decide ((words.drop 19).take 2 = ["רבי", "תנחום"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-tanchum» = true ∧
     (words.drop 0).take 9 = ["ה\"י", "דגביה", "דריבויא", "ריבויא", "היא", "ה\"י", "דגביה", "דמיעוטא", "מיעוטא"]) ∧
    (amplifies c ≠ amplifies (!c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-tanchum» = true ∧
     (words.drop 9).take 9 = ["והא", "לית", "ליה", "לר\"מ", "מכלל", "לאו", "אתה", "שומע", "הן"] ∧
     (words.drop 18).take 3 = ["אמר", "רבי", "תנחום"] ∧
     (words.drop 24).take 2 = ["הנקי", "כתיב"]) ∧
    (curseAvailable false r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheSpellingOfHinnaki
