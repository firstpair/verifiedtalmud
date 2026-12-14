import VerifiedTalmud.Catalog
/-! 43b:10–11. Tefillin on the head, tefillin on the arm, ritual fringes on garments and a mezuza on doorways are counted once each. David’s verse “seven times a day” is cited about them and is not part of the count. The first flag marks standing naked without garments bearing mitzvot, the second the circumcision in his flesh. He was distressed until he recalled his circumcision. -/
namespace Talmud.SurroundedByMitzvotDavidAtTheBath
open Catalog

def paragraph10 : List String := ["ת\"ר", "חביבין", "ישראל", "שסיבבן", "הקב\"ה", "במצות", "תפילין", "בראשיהן", "ותפילין", "בזרועותיהן", "וציצית", "בבגדיהן", "ומזוזה", "לפתחיהן", "ועליהן", "אמר", "דוד", "(תהלים", "קיט,", "קסד)", "שבע", "ביום", "הללתיך", "על", "משפטי", "צדקך"]
def paragraph11 : List String := ["ובשעה", "שנכנס", "דוד", "לבית", "המרחץ", "וראה", "עצמו", "עומד", "ערום", "אמר", "אוי", "לי", "שאעמוד", "ערום", "בלא", "מצוה", "וכיון", "שנזכר", "במילה", "שבבשרו", "נתיישבה", "דעתו", "לאחר", "שיצא", "אמר", "עליה", "שירה", "שנאמר", "(תהלים", "יב,", "א)", "למנצח", "על", "השמינית", "מזמור", "לדוד", "על", "מילה", "שניתנה", "בשמיני"]

def words : List String := paragraph10 ++ paragraph11
abbrev surrounding (head arm garments doors : Nat) : Nat := head + arm + garments + doors
abbrev distressed (naked circumcised : Bool) := naked && !circumcised

def inPassage (p : Person) : Bool :=
  if p = «king-david» then decide ((words.drop 15).take 2 = ["אמר", "דוד"]) else
  false

theorem textualCase (h a g d : Nat) :
    (inPassage «king-david» = true ∧
     (words.drop 8).take 6 = ["ותפילין", "בזרועותיהן", "וציצית", "בבגדיהן", "ומזוזה", "לפתחיהן"]) ∧
    (h = 1 → a = 1 → g = 1 → d = 1 → surrounding h a g d = 4) := by
  refine ⟨by decide, ?_⟩
  unfold surrounding
  omega

theorem consequence (c : Bool) :
    (inPassage «king-david» = true ∧
     (words.drop 42).take 6 = ["וכיון", "שנזכר", "במילה", "שבבשרו", "נתיישבה", "דעתו"]) ∧
    (distressed true true = false ∧ distressed true false = true ∧ distressed false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SurroundedByMitzvotDavidAtTheBath
