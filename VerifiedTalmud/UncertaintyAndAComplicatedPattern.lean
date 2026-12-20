import VerifiedTalmud.Catalog
/-! 53b:21. In Rabbi Yehoshua’s contrast distinguish uncertainty about a date from difficulty interpreting repeated events. Counting only the first source of uncertainty misses the second group. Model a mistake about dates independently of reasoning ability. Both a mistaken report and a complex pattern can call for clarification. Their shared consequence cannot identify which difficulty occurred. -/
namespace Talmud.UncertaintyAndAComplicatedPattern
open Catalog

def words : List String := ["א\"ר", "יהושע", "עד", "שאתם", "מתקנין", "את", "השוטות", "כו'", "הני"]
def context53bp17 : List String := ["א\"ר", "יהושע", "עד", "שאתם", "מתקנים", "את", "השוטות", "באו", "ותקנו", "את", "הפקחות"]
def context54ap1 : List String := ["שוטות", "נינהו", "טועות", "נינהו", "אלא", "תני", "טועות"]
def context54ap2 : List String := ["דתניא", "יום", "אחד", "טמא", "ויום", "אחד", "טהור", "משמשת", "שמיני", "ולילו", "עמו"]


def needsHelp (dateKnown scheduleClear : Bool) := !dateKnown || !scheduleClear

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 1).take 3 = ["יהושע", "עד", "שאתם"]) else
  false

theorem twoReasons (k c : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context53bp17.drop 7).take 4 = ["באו", "ותקנו", "את", "הפקחות"] ∧
     (context54ap2.drop 1).take 6 = ["יום", "אחד", "טמא", "ויום", "אחד", "טהור"] ∧
     (words.drop 2).take 5 = ["עד", "שאתם", "מתקנין", "את", "השוטות"]) ∧
    (needsHelp k c ≠ (!k) ↔ k = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases c <;> decide

theorem emendation (c : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (context54ap1.drop 2).take 5 = ["טועות", "נינהו", "אלא", "תני", "טועות"] ∧
     (words.drop 5).take 4 = ["את", "השוטות", "כו'", "הני"]) ∧
    (needsHelp false c = needsHelp c false ∧ needsHelp false true ≠ needsHelp true true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.UncertaintyAndAComplicatedPattern
