import VerifiedTalmud.Catalog
/-! 22b:4, 22b:24. Rav Pappa grants that method to both sides. On the Rabbis’ analogy, karet for a deliberate violation is a further necessary condition. The misuse case lacks it under either account of its penalty. Model the permission expressly given before pinching, holding fixed the woman’s new knowledge. It depends on using the same kind of offering in doubt and certainty. No later remedy is inferred. -/
namespace Talmud.DifferentRoutesToAnOfferingInDoubt
open Catalog

def paragraph4 : List String := ["אלא", "הכא", "היינו", "טעמא", "דרבנן", "דפטרי", "דגמירי", "מצות", "מצות", "מחטאת"]
def paragraph24 : List String := ["מתני׳", "האשה", "שהביאה", "חטאת", "העוף", "עד", "שלא", "נמלקה", "נודע", "לה", "שילדה", "ודאי", "תעשינה", "ודאי", "שממין", "שהיא", "מביאה", "על", "הודע", "מביאה", "על", "לא", "הודע"]
def context22bp3 : List String := ["אמר", "רב", "פפא", "דכולי", "עלמא", "למדין", "עליון", "מתחתון", "דאם", "כן", "צפון", "בבן", "בקר", "לא", "משכחת", "להו"]
def context22bp5 : List String := ["מה", "להלן", "דבר", "שחייבין", "על", "זדונו", "כרת", "ועל", "שגגתו", "חטאת", "ועל", "ספיקו", "אשם", "תלוי", "אף", "כל", "שחייבין", "על", "זדונו", "כרת", "ועל", "ספקו", "חטאת", "ועל", "שגגתו", "אשם", "תלוי"]
def context22bp6 : List String := ["לאפוקי", "מעילה", "דאין", "חייבין", "על", "זדונו", "כרת", "דתניא", "הזיד", "במעילה", "רבי", "אומר", "במיתה", "וחכמים", "אומרים", "באזהרה"]
def words : List String := paragraph4 ++ paragraph24

def possible (transfer karet : Bool) := transfer && karet
def convertBird (sameKind before : Bool) := sameKind && before

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((context22bp3.drop 0).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem limitation (t k : Bool) :
    (inPassage «rav-pappa» = true ∧
     (context22bp3.drop 3).take 5 = ["דכולי", "עלמא", "למדין", "עליון", "מתחתון"] ∧
     (context22bp5.drop 3).take 4 = ["שחייבין", "על", "זדונו", "כרת"] ∧
     (context22bp6.drop 0).take 7 = ["לאפוקי", "מעילה", "דאין", "חייבין", "על", "זדונו", "כרת"] ∧
     (words.drop 2).take 8 = ["היינו", "טעמא", "דרבנן", "דפטרי", "דגמירי", "מצות", "מצות", "מחטאת"]) ∧
    (possible t false = false ∧ (possible true k ≠ possible false k ↔ k = true)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases k <;> decide

theorem bird (s b : Bool) :
    ((words.drop 15).take 9 = ["עד", "שלא", "נמלקה", "נודע", "לה", "שילדה", "ודאי", "תעשינה", "ודאי"] ∧
     (words.drop 24).take 9 = ["שממין", "שהיא", "מביאה", "על", "הודע", "מביאה", "על", "לא", "הודע"]) ∧
    (convertBird s true ≠ convertBird s b ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.DifferentRoutesToAnOfferingInDoubt
