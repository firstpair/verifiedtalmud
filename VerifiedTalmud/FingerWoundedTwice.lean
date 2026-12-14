import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:18–20. The blood of the little finger, wounded, healed and wounded again, of an unmarried young man up to the age of twenty. Rav Naḥman bar Yitzḥak: where she entered the canopy but the marriage was not yet consummated, so he is still like an unmarried young man. -/
namespace Talmud.FingerWoundedTwice
open Catalog

def paragraph18 : List String := ["אמי", "ורדינאה", "א\"ר", "אבהו", "כדם", "אצבע", "קטנה", "של", "יד", "שנגפה", "וחייתה", "וחזרה", "ונגפה", "ולא", "של", "כל", "אדם", "אלא", "של", "בחור", "שלא", "נשא", "אשה", "ועד", "כמה", "עד", "בן", "עשרים"]
def paragraph19 : List String := ["מיתיבי", "תולה", "בבנה", "ובבעלה", "בשלמא", "בבנה", "משכחת", "לה", "אלא", "בעלה", "היכי", "משכחת", "לה"]
def paragraph20 : List String := ["אמר", "ר\"נ", "בר", "יצחק", "כגון", "שנכנסה", "לחופה", "ולא", "נבעלה"]

def words : List String := paragraph18 ++ paragraph19 ++ paragraph20
abbrev matchesRed (age : Nat) (unmarried : Bool) : Bool := unmarried && decide (age ≤ 20)
abbrev husbandCounts (canopy consummated : Bool) : Bool := canopy && !consummated

def inPassage (p : Person) : Bool :=
  if p = «ami-of-vardina» then decide ((words.drop 0).take 2 = ["אמי", "ורדינאה"]) else
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["א\"ר", "אבהו"]) else
  if p = «rav-nahman-b-yitzhak» then decide ((words.drop 42).take 3 = ["ר\"נ", "בר", "יצחק"]) else
  false

theorem textualCase  :
    (inPassage «ami-of-vardina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 13).take 15 = ["ולא", "של", "כל", "אדם", "אלא", "של", "בחור", "שלא", "נשא", "אשה", "ועד", "כמה", "עד", "בן", "עשרים"]) ∧
    (matchesRed 20 true = true ∧ matchesRed 21 true = false ∧ matchesRed 18 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «ami-of-vardina» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rav-nahman-b-yitzhak» = true ∧
     (words.drop 45).take 5 = ["כגון", "שנכנסה", "לחופה", "ולא", "נבעלה"]) ∧
    (husbandCounts true false = true ∧ husbandCounts c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FingerWoundedTwice
