import VerifiedTalmud.Catalog
/-! 94b:1–3. Index the cases in order. The boundary is the first point after death. The report itself does not move the boundary. Restrict the comparison to the impediment of a living wife’s sister. Take the two clauses of Rabbi Yose’s statement as a parity test. The Gemara opens by considering disqualification of the other household alone. -/
namespace Talmud.TwoHouseholdsAndTheLaterDeath
open Catalog

def paragraph1 : List String := ["לו", "ומותר", "בקרובות", "שניה", "ושניה", "מותרת", "בקרוביו", "ואם", "מתה", "ראשונה", "מותר", "בשניה"]
def paragraph2 : List String := ["אמרו", "לו", "מתה", "אשתו", "ונשא", "את", "אחותה", "ואחר", "כך", "אמרו", "לו", "קיימת", "היתה", "ומתה", "הולד", "ראשון", "ממזר", "והאחרון", "אין", "ממזר", "ר'", "יוסי", "אומר", "כל", "שפוסל", "ע\"י", "אחרים", "פוסל", "ע\"י", "עצמו", "וכל", "שאין", "פוסל", "ע\"י", "אחרים", "אינו", "פוסל", "ע\"י", "עצמו:"]
def paragraph3 : List String := ["גמ׳", "ואע\"ג", "דאזיל", "אשתו", "וגיסו", "למדינת", "הים", "דאהני", "הני", "נשואים", "דקמיתסרא", "אשת", "גיסו", "אגיסו", "אפ\"ה", "אשת", "גיסו", "אסירא", "אשתו", "שריא", "ולא"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev parity2028 (other own : Bool) := (other && own) || (!other && !own)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 32).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase (a b d : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 7).take 5 = ["ואם", "מתה", "ראשונה", "מותר", "בשניה"] ∧
     (words.drop 23).take 9 = ["קיימת", "היתה", "ומתה", "הולד", "ראשון", "ממזר", "והאחרון", "אין", "ממזר"]) ∧
    (a ≤ b → ((a < d ↔ b < d) ↔ d ≤ a ∨ b < d)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 32).take 10 = ["ר'", "יוסי", "אומר", "כל", "שפוסל", "ע\"י", "אחרים", "פוסל", "ע\"י", "עצמו"] ∧
     (words.drop 66).take 5 = ["אשת", "גיסו", "אסירא", "אשתו", "שריא"]) ∧
    ((o && !parity2028 o s) = true ↔ o = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases s <;> decide

end Talmud.TwoHouseholdsAndTheLaterDeath
