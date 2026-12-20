import VerifiedTalmud.Catalog
/-! 19b:3, 19b:4. Hold all other requirements fixed. Measure whole handbreadths and treat the stated height and wall separation as alternative minima for Rabbi Eliezer’s concession. The next exchange between Abaye and Rav Yosef applies the disagreement to a canopy. In the two configurations under consideration count the slope itself as sufficient on the broader view. -/
namespace Talmud.SlopingRoofAndOneHandbreadth
open Catalog

def paragraph3 : List String := ["גמ׳", "תנא", "מודה", "ר'", "אליעזר", "שאם", "הגביהה", "מן", "הקרקע", "טפח", "או", "שהפליגה", "מן", "הכותל", "טפח", "שהיא", "כשרה"]
def paragraph4 : List String := ["מאי", "טעמייהו", "דרבנן", "שיפועי", "אהלים", "כאהלים", "דמו"]
def context19bp5 : List String := ["אביי", "אשכחיה", "לרב", "יוסף", "דקא", "גני", "בכילת", "חתנים", "בסוכה", "אמר", "ליה", "כמאן", "כר'", "אליעזר", "שבקת", "רבנן", "ועבדת", "כר'", "אליעזר"]
def context19bp2 : List String := ["מתני׳", "העושה", "סוכתו", "כמין", "צריף", "או", "שסמכה", "לכותל", "ר'", "אליעזר", "פוסל", "מפני", "שאין", "לה", "גג", "וחכמים", "מכשירין:"]
def words : List String := paragraph3 ++ paragraph4

def strictRoof (raised separated : Nat) := decide (1 ≤ raised ∨ 1 ≤ separated)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 3).take 2 = ["ר'", "אליעזר"]) else
  if p = «abaye» then decide ((context19bp5.drop 0).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((context19bp5.drop 2).take 2 = ["לרב", "יוסף"]) else
  false

theorem twoWaysToQualify (r s : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context19bp2.drop 11).take 4 = ["מפני", "שאין", "לה", "גג"] ∧
     (words.drop 6).take 9 = ["הגביהה", "מן", "הקרקע", "טפח", "או", "שהפליגה", "מן", "הכותל", "טפח"]) ∧
    (strictRoof r s = true ↔ 0 < r+s) := by
  refine ⟨by decide, ?_⟩
  simp [strictRoof] <;> omega

theorem slopeAlone (r s : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 20).take 4 = ["שיפועי", "אהלים", "כאהלים", "דמו"]) ∧
    (strictRoof r s ≠ true ↔ r = 0 ∧ s = 0) := by
  refine ⟨by decide, ?_⟩
  simp [strictRoof] <;> omega

end Talmud.SlopingRoofAndOneHandbreadth
