import VerifiedTalmud.Catalog
/-! 28a:1–3. Rav Aḥa challenges Rava’s threshold before Rav Ashi. Use integer subunits of volume with one olive-bulk larger than a single subunit. An oath about eating the whole loaf can still be unfinished below the threshold. In the first explanation release regarding the final olive-bulk reaches the earlier eating. In the whole-loaf branch a remnant still needs significance for consultation. Isolate the interval in which incompletion alone would give a different answer. -/
namespace Talmud.AnOliveBulkRemaining
open Catalog

def paragraph1 : List String := ["אפי'", "כל", "שהוא", "נמי"]
def paragraph2 : List String := ["אי", "בעית", "אימא", "שלא", "אוכל", "אי", "בעית", "אימא", "שלא", "אוכלנה", "איבעית", "אימא", "שלא", "אוכל", "מיגו", "דמהניא", "ליה", "שאלה", "אכזית", "בתרא", "מהניא", "ליה", "שאלה", "נמי", "אכזית", "קמא"]
def paragraph3 : List String := ["ואיבעית", "אימא", "שלא", "אוכלנה", "אי", "שייר", "כזית", "חשיב", "לאיתשולי", "עליה", "ואי", "לא", "לא", "חשיב", "לאיתשולי", "עליה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
def context27bp18 : List String := ["אמר", "רבא", "נשבע", "על", "ככר", "ואכלה", "אם", "שייר", "ממנה", "כזית", "נשאל", "עליה", "אכלה", "כולה", "אין", "נשאל", "עליה"]
def context27bp19 : List String := ["א\"ל", "רב", "אחא", "בריה", "דרבא", "לרב", "אשי", "ה\"ד", "אי", "דאמר", "שלא", "אוכל", "מכזית", "קמא", "עבדיה", "לאיסוריה", "אי", "דאמר", "שלא", "אוכלנה", "מאי", "איריא", "כזית"]
def unfinished (remaining : Nat) := 0 < remaining
def substantial (remaining olive : Nat) := olive ≤ remaining
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context27bp18.drop 0).take 2 = ["אמר", "רבא"]) else
  if p = «rav-aha-b-rava» then decide ((context27bp19.drop 1).take 4 = ["רב", "אחא", "בריה", "דרבא"]) else
  if p = «rav-ashi» then decide ((context27bp19.drop 5).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (o : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-aha-b-rava» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 0).take 4 = ["אפי'", "כל", "שהוא", "נמי"]) ∧
    (1 < o → unfinished 1 ∧ ¬ substantial 1 o) := by
  refine ⟨by decide, ?_⟩
  simp [unfinished, substantial] <;> omega

theorem consequence (r o : Nat) :
    ((words.drop 24).take 6 = ["מהניא", "ליה", "שאלה", "נמי", "אכזית", "קמא"] ∧
     (words.drop 34).take 6 = ["אי", "שייר", "כזית", "חשיב", "לאיתשולי", "עליה"]) ∧
    (unfinished r ∧ ¬ substantial r o ↔ 0 < r ∧ r < o) := by
  refine ⟨by decide, ?_⟩
  simp [unfinished, substantial]

end Talmud.AnOliveBulkRemaining
