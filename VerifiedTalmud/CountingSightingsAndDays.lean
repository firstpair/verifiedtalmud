import VerifiedTalmud.Catalog
/-! 73a:9, 73a:10, 73a:11. The proposed analogy expands the specific mode of transmission to the other case. The repeated pronoun blocks just that expansion. Other modes of impurity remain outside this test. For the three candidate lengths take the three-day case as the initial anchor. Model the baraita’s textual derivation in the discussion distinguishing Rabbi Akiva’s method from Rabbi Elazar ben Azarya’s appeal to tradition. Use the readings of “days” and “all the days” as successive one-day extensions of the same three-element range. -/
namespace Talmud.CountingSightingsAndDays
open Catalog

def paragraph9 : List String := ["והלא", "דין", "הוא", "ומה", "היא", "שאינה", "מטמאה", "בראיות", "כבימים", "מטמאה", "את", "בועלה", "הוא", "שמטמא", "בראיות", "כבימים", "אינו", "דין", "שמטמא", "מה", "שהוא", "בועל", "ת\"ל", "היא", "היא", "מטמאה", "את", "בועלה", "ואין", "הזב", "מטמא", "מה", "שהוא", "בועל"]
def paragraph10 : List String := ["ומנין", "שהוא", "עושה", "משכב", "ומושב", "ת\"ל", "(ויקרא", "טו,", "כו)", "כמשכב", "נדתה"]
def paragraph11 : List String := ["ואין", "לי", "אלא", "שלשה", "ימים", "שני", "ימים", "מנין", "ת\"ל", "ימי", "יום", "אחד", "מנין", "ת\"ל", "כל", "ימי"]
def context73ap13 : List String := ["אלמא", "קראי", "נינהו", "לר\"ע", "קראי", "לר'", "אלעזר", "בן", "עזריה", "הלכתא"]
def context73ap8 : List String := ["טמאה", "מלמד", "שמטמאה", "את", "בועלה", "כנדה", "היא", "היא", "מטמאה", "את", "בועלה", "ואין", "הזב", "מטמא", "מה", "שהוא", "בועל"]
def context73ap7 : List String := ["ואין", "לי", "אלא", "שלשה", "ימים", "שני", "ימים", "מנין", "ת\"ל", "ימי", "יום", "אחד", "מנין", "ת\"ל", "כל", "ימי"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11

def dayRange (extendedDays : Nat) (day : Nat) : Prop :=
  1 ≤ day ∧ day ≤ 3 ∧ 3 ≤ day + extendedDays
def partnerEffect (femaleCase comparison : Bool) := femaleCase || comparison

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context73ap13.drop 3).take 2 = ["לר\"ע", "קראי"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((context73ap13.drop 6).take 3 = ["אלעזר", "בן", "עזריה"]) else
  false

theorem exception (f : Bool) :
    ((context73ap8.drop 11).take 6 = ["ואין", "הזב", "מטמא", "מה", "שהוא", "בועל"] ∧
     (words.drop 22).take 12 = ["ת\"ל", "היא", "היא", "מטמאה", "את", "בועלה", "ואין", "הזב", "מטמא", "מה", "שהוא", "בועל"]) ∧
    (partnerEffect f true ≠ partnerEffect f false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem bedding (d : Nat) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     (words.drop 34).take 5 = ["ומנין", "שהוא", "עושה", "משכב", "ומושב"]) ∧
    (dayRange 0 d ↔ d = 3) := by
  refine ⟨by decide, ?_⟩
  unfold dayRange
  omega

theorem shorter (d : Nat) :
    ((context73ap7.drop 5).take 5 = ["שני", "ימים", "מנין", "ת\"ל", "ימי"] ∧
     (words.drop 50).take 11 = ["שני", "ימים", "מנין", "ת\"ל", "ימי", "יום", "אחד", "מנין", "ת\"ל", "כל", "ימי"]) ∧
    ((dayRange 1 d ∧ ¬dayRange 0 d ↔ d = 2) ∧ (dayRange 2 d ∧ ¬dayRange 1 d ↔ d = 1)) := by
  refine ⟨by decide, ?_⟩
  unfold dayRange
  omega

end Talmud.CountingSightingsAndDays
