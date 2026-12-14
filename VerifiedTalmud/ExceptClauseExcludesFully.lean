import VerifiedTalmud.Catalog
/-! 82a:12–13. The flags mark a house in “the land of your possession” and a gentile’s house. The baraita excludes gentile houses entirely, which shows that “except” removes its object completely. The flags mark the clause “except so-and-so”, the clause “on condition that you do not marry so-and-so”, and Rabbi Eliezer’s view. With “except” she is not divorced for anyone; they disagree only on the condition, which Rabbi Eliezer allows. The tanna is Rabbi Yosei son of Rabbi Yehuda, not linked here because the text abbreviates his name. -/
namespace Talmud.ExceptClauseExcludesFully
open Catalog

def paragraph12 : List String := ["ועוד", "בתי", "עובדי", "כוכבים", "מי", "מטמאי", "והתניא", "(ויקרא", "יד,", "לד)", "ונתתי", "נגע", "צרעת", "בבית", "ארץ", "אחוזתכם", "ארץ", "אחוזתכם", "מטמאה", "בנגעים", "ואין", "בתי", "עובדי", "כוכבים", "מטמאין", "בנגעים", "אלא", "שמע", "מינה", "חוץ", "הוא", "ש\"מ"]
def paragraph13 : List String := ["מתני'", "דלא", "כי", "האי", "תנא", "דתניא", "אמר", "ר'", "יוסי", "בר'", "יהודה", "לא", "נחלקו", "רבי", "אליעזר", "וחכמים", "על", "המגרש", "את", "אשתו", "ואמר", "לה", "הרי", "את", "מותרת", "לכל", "אדם", "חוץ", "מפלוני", "שאינה", "מגורשת", "על", "מה", "נחלקו", "על", "המגרש", "אשתו", "ואמר", "לה", "הרי", "את", "מותרת", "לכל", "אדם", "על", "מנת", "שלא", "תנשאי", "לפלוני"]

def words : List String := paragraph12 ++ paragraph13
abbrev contracts (houseOfLand gentileHouse : Bool) := houseOfLand && !gentileHouse
abbrev divorced (exceptClause conditionClause eliezerView : Bool) := !exceptClause && (!conditionClause || eliezerView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 45).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 20).take 6 = ["ואין", "בתי", "עובדי", "כוכבים", "מטמאין", "בנגעים"]) ∧
    (contracts true false = true ∧ contracts h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (c e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 63).take 6 = ["על", "מה", "נחלקו", "על", "המגרש", "אשתו"]) ∧
    (divorced true c e = false ∧ divorced false true true = true ∧ divorced false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.ExceptClauseExcludesFully
