import VerifiedTalmud.Catalog
/-! 7b:3. Use the higher Nisan value and the lower Tishrei price in common units. A normal discount can reach half, including equality. Take whole monetary units and round a half unit down. Assume the other conditions of the poor tithe discussion and model only the cap. -/
namespace Talmud.TheOrdinarySeasonalDiscount
open Catalog

def words : List String := ["דכ\"ע", "נטרי", "עד", "ניסן", "ומזבני", "והאי", "הואיל", "ואצטריכא", "ליה", "זוזי", "זבין", "כדהשתא", "עד", "פלגא", "אורחיה", "למיזל", "טפי", "לאו", "אורחיה", "למיזל"]

def context7bp2 : List String := ["ואמר", "מר", "עלה", "לא", "צריכא", "דביומי", "ניסן", "יקרא", "ארעתא", "וביומי", "תשרי", "זל", "ארעתא"]
def ordinary (full now : Nat) := now ≤ full ∧ 2*(full-now) ≤ full
def coverage (full now : Nat) := min (full-now) (full/2)

theorem textualCase (full now : Nat) :
    ((words.drop 0).take 5 = ["דכ\"ע", "נטרי", "עד", "ניסן", "ומזבני"] ∧
     (words.drop 10).take 6 = ["זבין", "כדהשתא", "עד", "פלגא", "אורחיה", "למיזל"]) ∧
    (((context7bp2.drop 5).take 8 = ["דביומי", "ניסן", "יקרא", "ארעתא", "וביומי", "תשרי", "זל", "ארעתא"]) ∧ (ordinary full now ↔ now ≤ full ∧ full ≤ 2*now)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold ordinary
  omega

theorem consequence (full now : Nat) :
    ((words.drop 12).take 8 = ["עד", "פלגא", "אורחיה", "למיזל", "טפי", "לאו", "אורחיה", "למיזל"]) ∧
    (((context7bp2.drop 5).take 8 = ["דביומי", "ניסן", "יקרא", "ארעתא", "וביומי", "תשרי", "זל", "ארעתא"]) ∧ (now ≤ full → (coverage full now = full-now ↔ ordinary full now))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold ordinary coverage
  omega

end Talmud.TheOrdinarySeasonalDiscount
