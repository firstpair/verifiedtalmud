import VerifiedTalmud.Catalog
/-! 54b:1–3. The number is the group. The third group never reached that verse because it was small. The numbers are the base count and the six removed and six added. Six blasts of the Shabbat eve are dropped and six of Passover eve added. -/
namespace Talmud.TooFewToReachHallelAndSixForSix
open Catalog

def paragraph1 : List String := ["אי", "משום", "ערב", "הפסח", "לאו", "שיורא", "הוא", "דהא", "מני", "רבי", "יהודה", "היא", "דאמר", "מימיהם", "של", "כת", "שלישית", "לא", "הגיעה", "לומר", "(תהלים", "קטז,", "א)", "אהבתי", "כי", "ישמע", "ה'", "מפני", "שהיו", "עמה", "מועטין"]
def paragraph2 : List String := ["הא", "אוקימנא", "דלא", "כר'", "יהודה", "ודלמא", "האי", "תנא", "סבר", "לה", "כוותיה", "בחדא", "ופליג", "עליה", "בחדא"]
def paragraph3 : List String := ["אלא", "מאי", "שייר", "דהאי", "שייר", "שייר", "ערב", "הפסח", "שחל", "להיות", "בערב", "שבת", "אפיק", "שית", "ועייל", "שית:"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev reachedHallel (group : Nat) : Prop := group < 3
abbrev blasts (base removed added : Nat) : Nat := base - removed + added

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 9).take 4 = ["רבי", "יהודה", "היא", "דאמר"]) else
  false

theorem textualCase (g : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["מימיהם", "של", "כת", "שלישית", "לא", "הגיעה"]) ∧
    (g = 3 → ¬ reachedHallel g) := by
  refine ⟨by decide, ?_⟩
  unfold reachedHallel
  omega

theorem consequence (b r a : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 58).take 3 = ["אפיק", "שית", "ועייל"]) ∧
    (6 ≤ b → r = 6 → a = 6 → blasts b r a = b) := by
  refine ⟨by decide, ?_⟩
  unfold blasts
  omega

end Talmud.TooFewToReachHallelAndSixForSix
