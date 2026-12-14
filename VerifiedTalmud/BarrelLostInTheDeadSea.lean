import VerifiedTalmud.Catalog
/-! 74b:3–5. Reish Lakish speaks of one barrel of teruma mixed into one hundred, a total of one hundred and one; when one falls into the sea it is presumed to be the teruma barrel, and the remaining one hundred are permitted. The flags mark that Rav Naḥman’s ruling (rings of idol worship) or Reish Lakish’s ruling (barrels of teruma) is known, and whether the case is one of teruma. From Rav Naḥman alone the lenience would not reach teruma, which has a permitting factor; from Reish Lakish alone it would not reach a ring, whose fall is not noticed. Rav Naḥman appears only as an abbreviation and is not linked. -/
namespace Talmud.BarrelLostInTheDeadSea
open Catalog

def paragraph3 : List String := ["אמר", "ר\"ל", "חבית", "של", "תרומה", "שנתערבה", "במאה", "חביות", "ונפלה", "אחת", "מהן", "לים", "המלח", "הותרו", "כולן", "דאמרינן", "הך", "דנפל", "דאיסורא", "נפל"]
def paragraph4 : List String := ["ואיצטריך", "דר\"נ", "ואיצטריך", "דר\"ל", "דאי", "מדר\"נ", "הוה", "אמינא", "ה\"מ", "עבודת", "כוכבים", "דאין", "לה", "מתירין", "אבל", "תרומה", "דיש", "לה", "מתירין", "לא"]
def paragraph5 : List String := ["ואי", "מדר\"ל", "ה\"א", "חבית", "דמינכרא", "נפילתה", "אבל", "טבעת", "דלא", "מינכרא", "נפילתה", "לא", "צריכי"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5
abbrev permittedAfterFall (barrels fell : Nat) : Nat := barrels - fell
abbrev lenienceKnown (fromNahman fromLakish terumaCase : Bool) := if terumaCase then fromLakish else fromNahman

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["אמר", "ר\"ל"]) else
  false

theorem textualCase (t : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 2).take 6 = ["חבית", "של", "תרומה", "שנתערבה", "במאה", "חביות"]) ∧
    (t = 1 + 100 → permittedAfterFall t 1 = 100) := by
  refine ⟨by decide, ?_⟩
  unfold permittedAfterFall
  omega

theorem consequence (c : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 43).take 10 = ["חבית", "דמינכרא", "נפילתה", "אבל", "טבעת", "דלא", "מינכרא", "נפילתה", "לא", "צריכי"]) ∧
    (lenienceKnown true false true = false ∧ lenienceKnown false true false = false ∧ lenienceKnown true true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.BarrelLostInTheDeadSea
