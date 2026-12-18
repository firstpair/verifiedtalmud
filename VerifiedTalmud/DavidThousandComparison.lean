import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 10a:23. Rabbi Yehoshua ben Levi’s reading prefers a day of David’s Torah study to Solomon’s thousand offerings.
MODEL: Do not impose a price on either. Model the preference as a strict relation on tagged bundles and assume transitivity only for the conditional inference.
-/
namespace Talmud.DavidThousandComparison
open Catalog

def test (a b : Person) (pref : Person → Nat → Person → Nat → Prop) := pref a 1 b 1000

def attribution23 : List String := ["וא\"ר", "יהושע", "בן", "לוי", "מאי", "דכתיב", "(תהלים", "קכב,", "א)", "שיר", "המעלות", "לדוד", "שמחתי", "באומרים", "לי", "בית", "ה'", "נלך", "אמר", "דוד", "לפני", "הקדוש", "ברוך", "הוא", "רבש\"ע", "שמעתי", "בני", "אדם", "שהיו", "אומרים", "מתי", "ימות", "זקן", "זה", "ויבא", "שלמה", "בנו", "ויבנה", "בית", "הבחירה", "ונעלה", "לרגל", "ושמחתי", "אמר", "לו", "הקב\"ה", "(תהלים", "פד,", "יא)", "כי", "טוב", "יום", "בחצריך", "מאלף", "טוב", "לי", "יום", "אחד", "שאתה", "עוסק", "בתורה", "לפני", "מאלף", "עולות", "שעתיד", "שלמה", "בנך", "להקריב", "לפני", "על", "גבי", "המזבח:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution23.drop 1).take 3 = ["יהושע", "בן", "לוי"]) else
  false

theorem criterion (pref : Person → Nat → Person → Nat → Prop) (h : test «king-david» «king-solomon» pref) (asym : ∀ a n b m, pref a n b m → ¬pref b m a n) :
    (participant «rabbi-yehoshua-b-levi» = true) ∧
    (¬pref «king-solomon» 1000 «king-david» 1) := by
  refine ⟨by decide, ?_⟩
  exact asym _ _ _ _ h

theorem boundary (pref : Person → Nat → Person → Nat → Prop) (h : test «king-david» «king-solomon» pref) (tr : ∀ a n b m c k, pref a n b m → pref b m c k → pref a n c k) (x : Nat) (p : pref «king-solomon» 1000 «king-solomon» x) :
    (participant «rabbi-yehoshua-b-levi» = true) ∧
    (pref «king-david» 1 «king-solomon» x) := by
  refine ⟨by decide, ?_⟩
  exact tr _ _ _ _ _ _ h p

end Talmud.DavidThousandComparison
