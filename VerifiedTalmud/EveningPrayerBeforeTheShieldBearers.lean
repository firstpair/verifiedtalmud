import VerifiedTalmud.Catalog
/-! 27b:16–18. A true flag marks the answer “obligatory.” Rabban Gamliel said obligatory, and the student reports Rabbi Yehoshua as saying optional. The flags mark that he is alive and that the one who reports him is alive. -/
namespace Talmud.EveningPrayerBeforeTheShieldBearers
open Catalog

def paragraph16 : List String := ["בא", "לפני", "רבן", "גמליאל", "א\"ל", "תפלת", "ערבית", "רשות", "או", "חובה", "א\"ל", "חובה", "א\"ל", "והלא", "ר'", "יהושע", "אמר", "לי", "רשות", "א\"ל", "המתן", "עד", "שיכנסו", "בעלי", "תריסין", "לבית", "המדרש"]
def paragraph17 : List String := ["כשנכנסו", "בעלי", "תריסין", "עמד", "השואל", "ושאל", "תפלת", "ערבית", "רשות", "או", "חובה", "א\"ל", "רבן", "גמליאל", "חובה", "אמר", "להם", "רבן", "גמליאל", "לחכמים", "כלום", "יש", "אדם", "שחולק", "בדבר", "זה", "אמר", "ליה", "ר'", "יהושע", "לאו", "א\"ל", "והלא", "משמך", "אמרו", "לי", "רשות"]
def paragraph18 : List String := ["אמר", "ליה", "יהושע", "עמוד", "על", "רגליך", "ויעידו", "בך", "עמד", "רבי", "יהושע", "על", "רגליו", "ואמר", "אלמלא", "אני", "חי", "והוא", "מת", "יכול", "החי", "להכחיש", "את", "המת", "ועכשיו", "שאני", "חי", "והוא", "חי", "היאך", "יכול", "החי", "להכחיש", "את", "החי"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev disputed (firstObligatory secondObligatory : Bool) := firstObligatory != secondObligatory
abbrev canDeny (selfAlive otherAlive : Bool) := selfAlive && !otherAlive

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 3 = ["לפני", "רבן", "גמליאל"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 15).take 4 = ["יהושע", "אמר", "לי", "רשות"]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 5).take 5 = ["תפלת", "ערבית", "רשות", "או", "חובה"]) ∧
    (disputed true y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (s o : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 93).take 6 = ["היאך", "יכול", "החי", "להכחיש", "את", "החי"]) ∧
    (canDeny s o = true ↔ (s = true ∧ o = false)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.EveningPrayerBeforeTheShieldBearers
