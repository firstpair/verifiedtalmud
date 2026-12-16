import VerifiedTalmud.Catalog
/-! 32b:18–19. Rabbi Elazar reports Oshaya’s reading of the two clauses. With Sinai remembered, the first clause still calls for forgetting the calf. The reading assigns opposite outcomes to the two events. Equal outcomes fail both ways. -/
namespace Talmud.TheCalfAndSinaiInTheTwoClauses
open Catalog

def paragraph18 : List String := ["אמרה", "לפניו", "רבש\"ע", "הואיל", "ויש", "שכחה", "לפני", "כסא", "כבודך", "שמא", "תשכח", "לי", "מעשה", "סיני", "אמר", "לה", "(ישעיהו", "מט,", "טו)", "ואנכי", "לא", "אשכחך"]
def paragraph19 : List String := ["והיינו", "דא\"ר", "אלעזר", "א\"ר", "אושעיא", "מאי", "דכתיב", "גם", "אלה", "תשכחנה", "זה", "מעשה", "העגל", "ואנכי", "לא", "אשכחך", "זה", "מעשה", "סיני:"]

def words : List String := paragraph18 ++ paragraph19
abbrev fits108 (forgetCalf forgetSinai : Bool) := forgetCalf && !forgetSinai

def inPassage (p : Person) : Bool :=
  if p = «isaiah» then decide ((words.drop 16).take 1 = ["(ישעיהו"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 24).take 1 = ["אלעזר"]) else
  if p = «rabbi-oshaya» then decide ((words.drop 26).take 1 = ["אושעיא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «isaiah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 9).take 5 = ["שמא", "תשכח", "לי", "מעשה", "סיני"] ∧
     (words.drop 19).take 3 = ["ואנכי", "לא", "אשכחך"] ∧
     (words.drop 29).take 6 = ["גם", "אלה", "תשכחנה", "זה", "מעשה", "העגל"]) ∧
    (fits108 c false = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (b : Bool) :
    (inPassage «isaiah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-oshaya» = true ∧
     (words.drop 29).take 6 = ["גם", "אלה", "תשכחנה", "זה", "מעשה", "העגל"] ∧
     (words.drop 35).take 6 = ["ואנכי", "לא", "אשכחך", "זה", "מעשה", "סיני:"]) ∧
    (fits108 b b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.TheCalfAndSinaiInTheTwoClauses
