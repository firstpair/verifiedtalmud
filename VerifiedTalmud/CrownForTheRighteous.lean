import VerifiedTalmud.Catalog
/-! 111b:3–4. The first flag marks one who does His will (or awaits His salvation), the second one who makes himself humble like a remnant; “unto the remnant of His people” limits the crown to those who have both. “Spirit of justice” (subduing one’s inclination), “sits in judgment” (true judgment), “strength” (overcoming one’s inclination), “retaliate in battle” (the battle of Torah) and “to the gate” (those early and late in synagogues and study halls): five in all. -/
namespace Talmud.CrownForTheRighteous
open Catalog

def paragraph3 : List String := ["א\"ר", "אלעזר", "א\"ר", "חנינא", "עתיד", "הקב\"ה", "להיות", "עטרה", "בראש", "כל", "צדיק", "וצדיק", "שנאמר", "(ישעיהו", "כח,", "ה)", "ביום", "ההוא", "יהיה", "ה'", "צבאות", "לעטרת", "צבי", "ולצפירת", "תפארה", "לשאר", "עמו", "וגו'", "מאי", "לעטרת", "צבי", "ולצפירת", "תפארה", "לעושים", "רצונו", "ומצפים", "לישועתו", "יכול", "לכל", "ת\"ל", "לשאר", "עמו", "למי", "שמשים", "עצמו", "כשירים"]
def paragraph4 : List String := ["(ישעיהו", "כח,", "ו)", "ולרוח", "משפט", "ליושב", "על", "המשפט", "ולגבורה", "משיבי", "מלחמה", "שערה", "ולרוח", "משפט", "זה", "הרודה", "את", "יצרו", "וליושב", "על", "המשפט", "זה", "הדן", "דין", "אמת", "לאמיתו", "ולגבורה", "זה", "המתגבר", "ביצרו", "משיבי", "מלחמה", "זה", "שנושא", "ונותן", "במלחמתה", "של", "תורה", "שערה", "אלו", "שמשכימין", "ומעריבין", "בבתי", "כנסיות", "ובתי", "מדרשות"]

def words : List String := paragraph3 ++ paragraph4
abbrev crowned (doesHisWill humbleAsRemnant : Bool) := doesHisWill && humbleAsRemnant
abbrev readingsOfVerse (justice judgment strength battle gate : Nat) := justice + judgment + strength + battle + gate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 2).take 2 = ["א\"ר", "חנינא"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 39).take 3 = ["ת\"ל", "לשאר", "עמו"]) ∧
    (crowned true h = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (a b c d e : Nat) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 67).take 5 = ["זה", "הדן", "דין", "אמת", "לאמיתו"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → readingsOfVerse a b c d e = 5) := by
  refine ⟨by decide, ?_⟩
  unfold readingsOfVerse
  omega

end Talmud.CrownForTheRighteous
