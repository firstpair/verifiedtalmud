import VerifiedTalmud.Catalog
/-! 38a:12–13. The person intends to eat and the cure comes of itself; the flags mark intent to eat and an incidental cure. One who drinks for healing from the start still blesses, since he benefits; the first flag marks intent to heal, the second benefit. Rav is named; the parenthesized Shmuel is a textual addition and is left unnamed. -/
namespace Talmud.IntendedForEatingTheCureFollows
open Catalog

def paragraph12 : List String := ["לישנא", "אחרינא", "אלא", "מה", "אית", "לך", "למימר", "גברא", "לאכילה", "קא", "מכוין", "ורפואה", "ממילא", "קא", "הויא", "ה\"נ", "לאכילה", "קא", "מכוין", "ורפואה", "ממילא", "קא", "הויא"]
def paragraph13 : List String := ["וצריכא", "דרב", "(ושמואל)", "דאי", "מהאי", "ה\"א", "לאכילה", "קא", "מכוין", "ורפואה", "ממילא", "קא", "הויא", "אבל", "הכא", "כיון", "דלכתחלה", "לרפואה", "קא", "מכוין", "לא", "לבריך", "עלויה", "כלל", "קמ\"ל", "כיון", "דאית", "ליה", "הנאה", "מיניה", "בעי", "ברוכי:"]

def words : List String := paragraph12 ++ paragraph13
abbrev permittedShabbat (forEating cureIncidental : Bool) : Bool := forEating && cureIncidental
abbrev needsBlessing (forHealing hasBenefit : Bool) : Bool := hasBenefit || (forHealing && hasBenefit)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 23).take 2 = ["וצריכא", "דרב"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 7).take 8 = ["גברא", "לאכילה", "קא", "מכוין", "ורפואה", "ממילא", "קא", "הויא"]) ∧
    (permittedShabbat true true = true ∧ permittedShabbat false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (h : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 48).take 5 = ["כיון", "דאית", "ליה", "הנאה", "מיניה"]) ∧
    (needsBlessing true true = true ∧ needsBlessing h false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.IntendedForEatingTheCureFollows
