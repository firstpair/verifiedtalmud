import VerifiedTalmud.Catalog
import VerifiedTalmud.WrittenContentAndCaravanWalls
/-! 16a:1–2, 16a:3, 16a:4, 16a:5, 16a:6, 16a:16, 16a:17–18. Continue the caravan case. If passage in and out requires positive clearance, excluding those gaps gives Rav Pappa’s weak inequality. Forbidding even an exact fit gives the strict test. Use the young goat criterion for boards below three handbreadths. In whole handbreadths the gap can exceed a positive board width only in the stated case. Measure in whole handbreadths at the lower boundary and test only the comparison of gap and board. Apply the strict initial reading before the discussion about equality. A larger gap always fails. In the wide-board clause at or above four, use the two explicit cases. Equality gives opposite answers, while excess solid width gives permission in both zones. In cubits compare an ordinary breach with upright reeds bearing the stated overhead connection, keeping all other conditions fixed. For Rav Huna son of Rav Yehoshua a board of exactly three requires strict superiority over the gap. Below three it is passage of the kid that matters. The numerical tests agree at the boundary despite the two reasons. Measure in handbreadths. The Rabbis and Rabban Shimon ben Gamliel differ on closure between three inclusive and four exclusive. The next reply also uses four for the significance of the board itself. -/
namespace Talmud.ThreeWidthsAndTwoGroundsForFailure
open Catalog

def paragraph1 : List String := ["בעביטין", "בשליפין", "בקנים", "בקולחות", "מטלטלין", "בתוכה", "ובלבד", "שלא", "יהא", "בין", "גמל", "לגמל", "כמלא", "גמל", "ובין", "אוכף", "לאוכף", "כמלא", "אוכף", "ובין", "עביט", "לעביט", "כמלא", "עביט"]
def paragraph2 : List String := ["הכא", "נמי", "כשנכנס", "ויוצא"]
def paragraph3 : List String := ["תא", "שמע", "נמצאת", "אתה", "אומר", "שלש", "מדות", "במחיצות:", "כל", "שהוא", "פחות", "משלשה", "צריך", "שלא", "יהא", "בין", "זה", "לזה", "שלשה", "כדי", "שלא", "יזדקר", "הגדי", "בבת", "ראש"]
def paragraph4 : List String := ["כל", "שהוא", "ג'", "ומג'", "עד", "ד'", "צריך", "שלא", "יהא", "בין", "זה", "לזה", "כמלואו", "כדי", "שלא", "יהא", "פרוץ", "כעומד", "ואם", "היה", "פרוץ", "מרובה", "על", "העומד", "אף", "כנגד", "העומד", "אסור"]
def paragraph5 : List String := ["כל", "שהוא", "ד'", "ומארבעה", "עד", "עשר", "אמות", "צריך", "שלא", "יהא", "בין", "זה", "לזה", "כמלואו", "שלא", "יהא", "פרוץ", "כעומד", "ואם", "היה", "פרוץ", "כעומד", "כנגד", "העומד", "מותר", "כנגד", "הפרוץ", "אסור", "ואם", "היה", "עומד", "מרובה", "על", "הפרוץ", "אף", "כנגד", "הפרוץ", "מותר"]
def paragraph6 : List String := ["נפרצה", "ביותר", "מעשר", "אסור", "היו", "שם", "קנים", "הדוקרנים", "ועושה", "להן", "פיאה", "מלמעלה", "אפילו", "ביותר", "מעשר", "מותר"]
def paragraph16 : List String := ["משום", "דלא", "דמי", "פסולא", "דרישא", "לפסולא", "דסיפא", "פסולא", "דרישא", "כדי", "שלא", "יזדקר", "הגדי", "בבת", "אחת", "פסולא", "דסיפא", "שלא", "יהא", "פרוץ", "כעומד"]
def paragraph17 : List String := ["פחות", "משלשה", "מני", "רבנן", "היא", "דאמרי", "פחות", "משלשה", "אמרינן", "לבוד", "שלשה", "לא", "אמרינן", "לבוד"]
def paragraph18 : List String := ["אימא", "סיפא", "כל", "שהוא", "שלשה", "ומשלשה", "ועד", "ארבעה"]
def context16ap14 : List String := ["בשלמא", "לרב", "פפא", "משום", "הכי", "לא", "עריב", "להו", "ותני", "להו"]
def context16ap15 : List String := ["אלא", "לרב", "הונא", "בריה", "דרב", "יהושע", "ליערבינהו", "וליתננהו", "כל", "שהוא", "פחות", "משלשה", "ושלשה", "צריך", "שלא", "יהא", "בין", "זה", "לזה", "שלשה"]
def context16bp1 : List String := ["אתאן", "לרבן", "שמעון", "בן", "גמליאל", "דאמר", "פחות", "מארבעה", "לבוד", "דאי", "רבנן", "משלשה", "ועד", "ארבעה", "שלשה", "וארבעה", "חד", "הוא"]
def context15bp22 : List String := ["ת\"ש", "שיירא", "שחנתה", "בבקעה", "והקיפוה", "בגמלין", "באוכפות"]
def context16bp2 : List String := ["אמר", "אביי", "מדרישא", "רבנן", "סיפא", "נמי", "רבנן", "ומודו", "רבנן", "דכל", "למישרא", "כנגדו", "אי", "איכא", "מקום", "ארבעה", "חשיב", "ואי", "לא", "לא", "חשיב"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph16 ++ paragraph17 ++ paragraph18

open WrittenContentAndCaravanWalls
def near (limit gap : Nat) := gap < limit
def narrow (board gap : Nat) := if board < 3 then near 3 gap else gapAllowed true gap board
def areas (board gap : Nat) := (decide (gap ≤ board), decide (gap < board))
def opening (breach : Nat) (tied : Bool) := breach ≤ 10 ∨ tied = true

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context16ap14.drop 1).take 2 = ["לרב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((context16ap15.drop 1).take 5 = ["לרב", "הונא", "בריה", "דרב", "יהושע"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context16bp1.drop 1).take 4 = ["לרבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem clearance (b g : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (context15bp22.drop 4).take 3 = ["והקיפוה", "בגמלין", "באוכפות"] ∧
     (words.drop 7).take 7 = ["שלא", "יהא", "בין", "גמל", "לגמל", "כמלא", "גמל"] ∧
     (words.drop 26).take 2 = ["כשנכנס", "ויוצא"]) ∧
    ((¬(∃ d : Nat, 0 < d ∧ g = b+d) ↔ gapAllowed false g b) ∧ (gapAllowed true g b ↔ ¬b ≤ g)) := by
  refine ⟨by decide, ?_⟩
  constructor
  · change (¬ (∃ d : Nat, 0 < d ∧ g = b+d)) ↔ g ≤ b
    constructor
    · intro h
      apply Nat.le_of_not_gt
      intro gt
      exact h ⟨g-b, by omega, by omega⟩
    · rintro h ⟨d, hd, eq⟩
      omega
  · change g < b ↔ ¬ b ≤ g
    omega

theorem kid (b g : Nat) :
    ((words.drop 36).take 4 = ["כל", "שהוא", "פחות", "משלשה"] ∧
     (words.drop 47).take 6 = ["כדי", "שלא", "יזדקר", "הגדי", "בבת", "ראש"]) ∧
    (0 < b → b < 3 → ((narrow b g ∧ b < g) ↔ b = 1 ∧ g = 2)) := by
  refine ⟨by decide, ?_⟩
  intro pos upper
  simp [narrow, upper, near]
  omega

theorem middle (b g : Nat) :
    ((words.drop 56).take 3 = ["ומג'", "עד", "ד'"] ∧
     (words.drop 71).take 10 = ["ואם", "היה", "פרוץ", "מרובה", "על", "העומד", "אף", "כנגד", "העומד", "אסור"]) ∧
    (3 ≤ b → (narrow b g ↔ g < b) ∧ (b < g → ¬narrow b g)) := by
  refine ⟨by decide, ?_⟩
  intro hb
  simp [narrow, Nat.not_lt.mpr hb, gapAllowed]
  omega

theorem zones (b g : Nat) :
    ((words.drop 99).take 10 = ["ואם", "היה", "פרוץ", "כעומד", "כנגד", "העומד", "מותר", "כנגד", "הפרוץ", "אסור"] ∧
     (words.drop 109).take 10 = ["ואם", "היה", "עומד", "מרובה", "על", "הפרוץ", "אף", "כנגד", "הפרוץ", "מותר"]) ∧
    ((areas b g = (true,false) ↔ b = g) ∧ (areas b g = (true,true) ↔ g < b)) := by
  refine ⟨by decide, ?_⟩
  simp [areas] <;> omega

theorem overhead (w : Nat) :
    ((words.drop 119).take 4 = ["נפרצה", "ביותר", "מעשר", "אסור"] ∧
     (words.drop 127).take 8 = ["ועושה", "להן", "פיאה", "מלמעלה", "אפילו", "ביותר", "מעשר", "מותר"]) ∧
    ((opening w true ∧ ¬opening w false) ↔ 10 < w) := by
  refine ⟨by decide, ?_⟩
  simp [opening]

theorem sameCut (b g : Nat) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 136).take 6 = ["דלא", "דמי", "פסולא", "דרישא", "לפסולא", "דסיפא"] ∧
     (words.drop 144).take 4 = ["כדי", "שלא", "יזדקר", "הגדי"] ∧
     (words.drop 152).take 4 = ["שלא", "יהא", "פרוץ", "כעומד"]) ∧
    (b < 3 → (narrow b g ↔ narrow 3 g)) := by
  refine ⟨by decide, ?_⟩
  intro h
  simp [narrow, h, near, gapAllowed]

theorem thresholds (d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context16bp2.drop 12).take 5 = ["אי", "איכא", "מקום", "ארבעה", "חשיב"] ∧
     (words.drop 162).take 8 = ["פחות", "משלשה", "אמרינן", "לבוד", "שלשה", "לא", "אמרינן", "לבוד"] ∧
     (words.drop 172).take 6 = ["כל", "שהוא", "שלשה", "ומשלשה", "ועד", "ארבעה"]) ∧
    ((near 4 d ∧ ¬near 3 d) ↔ 3 ≤ d ∧ d < 4) := by
  refine ⟨by decide, ?_⟩
  unfold near
  omega

end Talmud.ThreeWidthsAndTwoGroundsForFailure
