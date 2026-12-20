import VerifiedTalmud.Catalog
/-! 25a:7. In the challenge to the exposition reported by Rabbi Abbahu from Rabbi Yoḥanan, take the six grounds for sacred items and the four signaled for teruma as equally weighted. The next side completes the four. Compare five ordinary grounds plus karet against four. To implement a preference based on karet alone by a score, give it a weight exceeding all four combined. -/
namespace Talmud.TheTwoMnemonicsForBurning
open Catalog

def words : List String := ["אדרבה", "תרומה", "לא", "ממעיטנא", "שכן", "מחפ\"ז", "סימן", "מיתה", "חומש"]
def context25ap3 : List String := ["ואיבעית", "אימא", "מדרבי", "אבהו", "דאמר", "רבי", "אבהו", "א\"ר", "יוחנן", "(דברים", "כו,", "יד)", "ולא", "בערתי", "ממנו", "בטמא", "ממנו", "אי", "אתה", "מבעיר", "אבל", "אתה", "מבעיר", "שמן", "של", "תרומה", "שנטמאת", "ואימא", "ממנו", "אי", "אתה", "מבעיר", "אבל", "אתה", "מבעיר", "שמן", "של", "קדש", "שנטמא"]
def context25ap6 : List String := ["ומה", "ראית", "מסתברא", "קדש", "לא", "ממעיטנא", "שכן", "סימן", "פנ\"ק", "עכ\"ס", "פיגול", "נותר", "קרבן", "מעילה", "וכרת", "אסור", "לאונן"]
def context25bp1 : List String := ["ואין", "לה", "פדיון", "ואסורה", "לזרים", "הנך", "נפישן"]
def context25bp2 : List String := ["ואיבעית", "אימא", "קדש", "חמור", "שכן", "ענוש", "כרת", "רב", "נחמן", "בר", "יצחק", "אמר", "אמר", "קרא", "(דברים", "יח,", "ד)", "תתן", "לו", "לו", "ולא", "לאורו", "מכלל", "דבת", "אורו", "הוא:"]


def greater (others weight : Nat) := decide (4 < others + weight)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((context25ap3.drop 4).take 3 = ["דאמר", "רבי", "אבהו"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context25ap3.drop 7).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem whichExclusion (n : Nat) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context25ap6.drop 10).take 7 = ["פיגול", "נותר", "קרבן", "מעילה", "וכרת", "אסור", "לאונן"] ∧
     (words.drop 0).take 4 = ["אדרבה", "תרומה", "לא", "ממעיטנא"]) ∧
    ((6 < 4+n ↔ 3 ≤ n) ∧ (6 = 4+n ↔ n = 2)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem alternativeReasons (w : Nat) :
    ((context25ap6.drop 10).take 7 = ["פיגול", "נותר", "קרבן", "מעילה", "וכרת", "אסור", "לאונן"] ∧
     (context25bp1.drop 0).take 7 = ["ואין", "לה", "פדיון", "ואסורה", "לזרים", "הנך", "נפישן"] ∧
     (context25bp2.drop 2).take 5 = ["קדש", "חמור", "שכן", "ענוש", "כרת"] ∧
     (words.drop 4).take 5 = ["שכן", "מחפ\"ז", "סימן", "מיתה", "חומש"]) ∧
    (greater 5 1 = true ∧ (greater 0 w = true ↔ 5 ≤ w)) := by
  refine ⟨by decide, ?_⟩
  simp [greater] <;> omega

end Talmud.TheTwoMnemonicsForBurning
