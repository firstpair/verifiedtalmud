import VerifiedTalmud.Catalog
/-! 59a:2–3. The flags mark a gentile and engagement in Torah study. Rabbi Yochanan derives liability from “Moses commanded us a Torah, an inheritance”: an inheritance for us, not for them. Study of their own seven commandments (later in the passage) is not modeled. The seven Noahide commandments stay seven: the Torah-study prohibition adds nothing because it falls under theft (inheritance) or the betrothed maiden (stoning). -/
namespace Talmud.TorahAnInheritanceForUs
open Catalog

def paragraph2 : List String := ["ואמר", "ר'", "יוחנן", "עובד", "כוכבים", "שעוסק", "בתורה", "חייב", "מיתה", "שנאמר", "(דברים", "לג,", "ד)", "תורה", "צוה", "לנו", "משה", "מורשה", "לנו", "מורשה", "ולא", "להם"]
def paragraph3 : List String := ["וליחשבה", "גבי", "שבע", "מצות", "מ\"ד", "מורשה", "מיגזל", "קא", "גזיל", "לה", "מאן", "דאמר", "מאורסה", "דינו", "כנערה", "המאורסה", "דבסקילה"]

def words : List String := paragraph2 ++ paragraph3
abbrev liableDeath (gentile studiesTorah : Bool) : Bool := gentile && studiesTorah
abbrev counted (listed extra : Nat) : Nat := listed + extra

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["ואמר", "ר'", "יוחנן"]) else
  if p = «moses» then decide ((words.drop 14).take 3 = ["צוה", "לנו", "משה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 3).take 6 = ["עובד", "כוכבים", "שעוסק", "בתורה", "חייב", "מיתה"]) ∧
    (liableDeath true true = true ∧ liableDeath false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «moses» = true ∧
     (words.drop 22).take 4 = ["וליחשבה", "גבי", "שבע", "מצות"]) ∧
    (counted 7 e = 7 ↔ e = 0) := by
  refine ⟨by decide, ?_⟩
  unfold counted
  omega

end Talmud.TorahAnInheritanceForUs
