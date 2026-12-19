import VerifiedTalmud.Catalog
/-! 23a:12–13. Rava invokes four sin offerings and one guilt offering. Hold all except the value test fixed. The positive and negative results cannot coexist for equal values. Rav Naḥman offers size or seasonal spoilage as alternatives. In common monetary units a positive drop alone is insufficient unless it crosses the one-peruta cutoff. -/
namespace Talmud.ValueOfLeftoverFat
open Catalog

def paragraph12 : List String := ["והא", "יש", "אוכל", "אכילה", "אחת", "דקתני", "ביה", "נותר", "וקתני", "מביא", "ארבע", "חטאות", "ואשם", "אחד"]
def paragraph13 : List String := ["אמר", "ליה", "ההיא", "בגסה", "וההיא", "בדקה", "ולא", "קשיא", "ההיא", "בימות", "הגשמים", "הכא", "בימות", "החמה:"]

def words : List String := paragraph12 ++ paragraph13
def context23ap10 : List String := ["חתיכת", "חלב", "וחתיכת", "קדש", "[כו']", "חתיכת", "חלב", "וחתיכת", "חלב", "קודש", "כו'", "חתיכת", "חלב", "וחתיכת", "חלב", "נותר", "כו':", "א\"ל", "רבא", "לרב", "נחמן", "וליתי", "נמי", "אשם", "ודאי", "דנותר", "דקדש", "הוא", "אמר", "ליה", "דלית", "ביה", "שוה", "פרוטה"]
def meets (price unit : Nat) := unit ≤ price
def contrast (first second unit : Nat) := meets first unit ∧ ¬ meets second unit
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context23ap10.drop 18).take 1 = ["רבא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((context23ap10.drop 19).take 2 = ["לרב", "נחמן"]) else
  false

theorem textualCase (p q u : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 1).take 7 = ["יש", "אוכל", "אכילה", "אחת", "דקתני", "ביה", "נותר"] ∧
     (words.drop 9).take 5 = ["מביא", "ארבע", "חטאות", "ואשם", "אחד"]) ∧
    (((context23ap10.drop 30).take 4 = ["דלית", "ביה", "שוה", "פרוטה"]) ∧ (contrast p q u → p ≠ q ∧ q < p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold contrast meets
  omega

theorem consequence (q loss u : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     (words.drop 16).take 4 = ["ההיא", "בגסה", "וההיא", "בדקה"] ∧
     (words.drop 22).take 6 = ["ההיא", "בימות", "הגשמים", "הכא", "בימות", "החמה:"]) ∧
    (((context23ap10.drop 30).take 4 = ["דלית", "ביה", "שוה", "פרוטה"]) ∧ (contrast (q+loss) q u ↔ q < u ∧ u-q ≤ loss)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold contrast meets
  omega

end Talmud.ValueOfLeftoverFat
