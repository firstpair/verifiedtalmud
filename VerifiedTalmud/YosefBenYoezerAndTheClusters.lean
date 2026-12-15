import VerifiedTalmud.Catalog
/-! 15b:16–18. The baraita says the leaders from Moses until the death of Yosef ben Yo’ezer of Tzereida had no flaw; the catalog entry for Yose ben Yo’ezer carries this spelling (יוסף) as an alias. Anyone the model marks as that endpoint is he. The pious man kept a goat for its milk; the Sages found no sin in him but that of the goat. The inputs count the goat and any other sin; with none other found, the count is one. -/
namespace Talmud.YosefBenYoezerAndTheClusters
open Catalog

def paragraph16 : List String := ["במתניתא", "תנא", "כל", "אשכולות", "שעמדו", "לישראל", "מימות", "משה", "עד", "שמת", "יוסף", "בן", "יועזר", "איש", "צרידה", "לא", "היה", "בהם", "שום", "דופי", "מכאן", "ואילך", "היה", "בהן", "שום", "דופי"]
def paragraph17 : List String := ["והתניא", "מעשה", "בחסיד", "אחד", "שהיה", "גונח", "מלבו", "ושאלו", "לרופאים", "ואמרו", "אין", "לו", "תקנה", "עד", "שיינק", "חלב", "רותח", "שחרית", "והביאו", "עז", "וקשרו", "לו", "בכרעי", "מיטתו", "והיה", "יונק", "ממנה", "חלב"]
def paragraph18 : List String := ["למחר", "נכנסו", "חביריו", "לבקרו", "כיון", "שראו", "העז", "אמרו", "ליסטים", "מזויין", "בתוך", "ביתו", "ואנו", "נכנסים", "לבקרו", "ישבו", "ובדקו", "ולא", "מצאו", "בו", "עון", "אלא", "של", "אותה", "העז", "בלבד"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev markedEnd (p : Person) : Bool := decide (p = «yose-b-yoezer»)
abbrev sinsFound (goat others : Nat) : Nat := goat + others

def inPassage (p : Person) : Bool :=
  if p = «yose-b-yoezer» then decide ((words.drop 10).take 3 = ["יוסף", "בן", "יועזר"]) else
  false

theorem textualCase  :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 8).take 5 = ["עד", "שמת", "יוסף", "בן", "יועזר"]) ∧
    (∀ p : Person, markedEnd p = true → p = «yose-b-yoezer») := by
  refine ⟨by decide, ?_⟩
  intro p h
  exact of_decide_eq_true h

theorem consequence (o : Nat) :
    (inPassage «yose-b-yoezer» = true ∧
     (words.drop 74).take 5 = ["עון", "אלא", "של", "אותה", "העז"]) ∧
    (sinsFound 1 0 = 1 ∧ sinsFound 1 o = 1 + o) := by
  refine ⟨by decide, ?_⟩
  unfold sinsFound
  omega

end Talmud.YosefBenYoezerAndTheClusters
