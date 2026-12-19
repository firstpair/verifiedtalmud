import VerifiedTalmud.Catalog
/-! 33b:11–14. Jubilee supplies the shofar directly. Test the effect of applying the shared month to Rosh HaShana, the other occasion in the baraita. Write one unit as a list. Transfer both instructions from Jubilee by the same comparison. A single flanking blast on either side leaves the sequence incomplete. -/
namespace Talmud.APlainBlastOnEitherSide
open Catalog

def paragraph11 : List String := ["תנו", "רבנן", "מנין", "שבשופר", "ת\"ל", "(ויקרא", "כה,", "ט)", "והעברת", "שופר", "תרועה"]
def paragraph12 : List String := ["אין", "לי", "אלא", "ביובל", "בראש", "השנה", "מנין", "תלמוד", "לומר", "בחדש", "השביעי", "שאין", "תלמוד", "לומר", "בחדש", "השביעי", "ומה", "תלמוד", "לומר", "בחדש", "השביעי", "שיהיו", "כל", "תרועות", "של", "חדש", "שביעי", "זה", "כזה"]
def paragraph13 : List String := ["ומנין", "שפשוטה", "לפניה", "ת\"ל", "והעברת", "שופר", "תרועה", "ומנין", "שפשוטה", "לאחריה", "ת\"ל", "תעבירו", "שופר"]
def paragraph14 : List String := ["ואין", "לי", "אלא", "ביובל", "בראש", "השנה", "מנין", "ת\"ל", "בחדש", "השביעי"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14
def context34ap1 : List String := ["שאין", "ת\"ל", "בחדש", "השביעי", "ומה", "ת\"ל", "בחדש", "השביעי", "שיהו", "כל", "תרועות", "החדש", "השביעי", "זה", "כזה"]
inductive Blast where
  | plain | brokenSound
  deriving DecidableEq
def rule (jubilee inherited : Bool) := jubilee || inherited
def sequenceOf (before afterOther : Bool) : List Blast :=
  (if before then [.plain] else []) ++ [.brokenSound] ++ (if afterOther then [.plain] else [])

theorem textualCase (jubilee : Bool) :
    ((words.drop 2).take 2 = ["מנין", "שבשופר"] ∧
     (words.drop 8).take 3 = ["והעברת", "שופר", "תרועה"] ∧
     (words.drop 11).take 7 = ["אין", "לי", "אלא", "ביובל", "בראש", "השנה", "מנין"] ∧
     (words.drop 32).take 8 = ["שיהיו", "כל", "תרועות", "של", "חדש", "שביעי", "זה", "כזה"]) ∧
    (rule jubilee false ≠ rule jubilee true ↔ jubilee = false) := by
  refine ⟨by decide, ?_⟩
  cases jubilee <;> decide

theorem consequence (before lastOne j : Bool) :
    ((words.drop 40).take 3 = ["ומנין", "שפשוטה", "לפניה"] ∧
     (words.drop 47).take 3 = ["ומנין", "שפשוטה", "לאחריה"] ∧
     (words.drop 51).take 2 = ["תעבירו", "שופר"] ∧
     (words.drop 53).take 10 = ["ואין", "לי", "אלא", "ביובל", "בראש", "השנה", "מנין", "ת\"ל", "בחדש", "השביעי"]) ∧
    (((context34ap1.drop 8).take 7 = ["שיהו", "כל", "תרועות", "החדש", "השביעי", "זה", "כזה"]) ∧ ((sequenceOf before lastOne = [.plain,.brokenSound,.plain] ↔ before = true ∧ lastOne = true) ∧ sequenceOf (rule j true) (rule j true) = [.plain,.brokenSound,.plain])) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases before <;> cases lastOne <;> cases j <;> decide

end Talmud.APlainBlastOnEitherSide
