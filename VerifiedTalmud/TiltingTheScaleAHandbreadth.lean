import VerifiedTalmud.Catalog
/-! 88b:1–3. If he weighs exactly he adds one tenth for liquids and one twentieth for dry goods. The flag marks liquids; the number is the amount sold. Reish Lakish reads “a perfect and just weight” as “be just from your own and give him”; the Gemara asks how, if that is Torah law, he may weigh exactly. The first flag is a Torah-level duty; the second exact weighing. -/
namespace Talmud.TiltingTheScaleAHandbreadth
open Catalog

def paragraph1 : List String := ["וחייב", "להכריע", "לו", "טפח", "היה", "שוקל", "לו", "עין", "בעין", "נותן", "לו", "גירומין", "אחד", "לעשרה", "בלח", "ואחד", "לעשרים", "ביבש"]
def paragraph2 : List String := ["מקום", "שנהגו", "למוד", "בדקה", "לא", "ימוד", "בגסה", "בגסה", "לא", "ימוד", "בדקה", "למחוק", "לא", "יגדוש", "לגדוש", "לא", "ימחוק:"]
def paragraph3 : List String := ["גמ׳", "מנהני", "מילי", "אמר", "ר\"ל", "דאמר", "קרא", "(דברים", "כה,", "טו)", "אבן", "שלמה", "וצדק", "צדק", "משלך", "ותן", "לו", "א\"ה", "אימא", "סיפא", "היה", "שוקל", "לו", "עין", "בעין", "נותן", "לו", "גירומין", "ואי", "הכרעה", "דאורייתא", "היכי", "יהיב", "ליה", "עין", "בעין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev extra (wet : Bool) (amount : Nat) : Nat := if wet then amount / 10 else amount / 20
abbrev tiltOwed (biblical exactWeigh : Bool) := !exactWeigh || !biblical

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 38).take 4 = ["אמר", "ר\"ל", "דאמר", "קרא"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 12).take 6 = ["אחד", "לעשרה", "בלח", "ואחד", "לעשרים", "ביבש"]) ∧
    (extra true (10 * n) = n ∧ extra false (20 * n) = n) := by
  refine ⟨by decide, ?_⟩
  constructor <;> simp [extra]

theorem consequence (b : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 45).take 7 = ["אבן", "שלמה", "וצדק", "צדק", "משלך", "ותן", "לו"]) ∧
    (tiltOwed true true = false ∧ tiltOwed b false = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TiltingTheScaleAHandbreadth
