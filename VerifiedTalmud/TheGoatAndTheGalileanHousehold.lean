import VerifiedTalmud.Catalog
/-! 80a:6–7. Keep the goat in both accounts, first the friends’ inquiry and then the man’s own statement. Agreement on this sole finding requires zero other offenses in each report, independently of the earlier reason for keeping it. Rabbi Yishmael explains that even the nearby woods required crossing a private field. Bypassing that field removes one objection, leaving the separate criticism of adjudicating monetary cases alone. -/
namespace Talmud.TheGoatAndTheGalileanHousehold
open Catalog

def paragraph6 : List String := ["ישבו", "ובדקו", "ולא", "מצאו", "בו", "אלא", "אותו", "עון", "של", "אותה", "העז", "ואף", "הוא", "בשעת", "מיתתו", "אמר", "יודע", "אני", "שאין", "בי", "עון", "אלא", "עון", "אותה", "העז", "שעברתי", "על", "דברי", "חברי:"]
def paragraph7 : List String := ["אמר", "ר'", "ישמעאל", "מבעלי", "בתים", "שבגליל", "העליון", "היו", "בית", "אבא", "ומפני", "מה", "חרבו", "שהיו", "מרעין", "בחורשין", "ודנין", "דיני", "ממונות", "ביחיד", "ואע\"פ", "שהיו", "להם", "חורשים", "סמוך", "לבתיהם", "שדה", "קטנה", "היתה", "ומעבירין", "דרך", "עליה"]

def words : List String := paragraph6 ++ paragraph7
def context80ap7 : List String := ["אמר", "ר'", "ישמעאל", "מבעלי", "בתים", "שבגליל", "העליון", "היו", "בית", "אבא", "ומפני", "מה", "חרבו", "שהיו", "מרעין", "בחורשין", "ודנין", "דיני", "ממונות", "ביחיד", "ואע\"פ", "שהיו", "להם", "חורשים", "סמוך", "לבתיהם", "שדה", "קטנה", "היתה", "ומעבירין", "דרך", "עליה"]
def context80ap4 : List String := ["ת\"ר", "מעשה", "בחסיד", "אחד", "שהיה", "גונח", "מלבו", "ושאלו", "לרופאים", "ואמרו", "אין", "לו", "תקנה", "עד", "שינק", "חלב", "רותח", "משחרית", "לשחרית", "והביאו", "לו", "עז", "וקשרו", "לו", "בכרעי", "המטה", "והיה", "יונק", "ממנה", "משחרית", "לשחרית"]
def context80ap5 : List String := ["לימים", "נכנסו", "חביריו", "לבקרו", "כיון", "שראו", "אותה", "העז", "קשורה", "בכרעי", "המטה", "חזרו", "לאחוריהם", "ואמרו", "לסטים", "מזויין", "בביתו", "של", "זה", "ואנו", "נכנסין", "אצלו"]
def soleFinding (goat : Bool) (others : Nat) := goat = true ∧ others = 0
def objections (cross alone : Bool) : Nat := (if cross then 1 else 0) + (if alone then 1 else 0)
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((context80ap7.drop 1).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase (a b : Nat) :
    ((words.drop 0).take 11 = ["ישבו", "ובדקו", "ולא", "מצאו", "בו", "אלא", "אותו", "עון", "של", "אותה", "העז"] ∧
     (words.drop 16).take 13 = ["יודע", "אני", "שאין", "בי", "עון", "אלא", "עון", "אותה", "העז", "שעברתי", "על", "דברי", "חברי:"]) ∧
    (((context80ap4.drop 19).take 7 = ["והביאו", "לו", "עז", "וקשרו", "לו", "בכרעי", "המטה"] ∧ (context80ap5.drop 11).take 2 = ["חזרו", "לאחוריהם"]) ∧ ((soleFinding true a ∧ soleFinding true b) ↔ a + b = 0)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  simp [soleFinding]

theorem consequence (alone : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 32).take 7 = ["מבעלי", "בתים", "שבגליל", "העליון", "היו", "בית", "אבא"] ∧
     (words.drop 42).take 7 = ["שהיו", "מרעין", "בחורשין", "ודנין", "דיני", "ממונות", "ביחיד"] ∧
     (words.drop 55).take 6 = ["שדה", "קטנה", "היתה", "ומעבירין", "דרך", "עליה"]) ∧
    (objections true alone = objections false alone + 1 ∧ (objections false alone = 1 ↔ alone = true)) := by
  refine ⟨by decide, ?_⟩
  cases alone <;> decide

end Talmud.TheGoatAndTheGalileanHousehold
