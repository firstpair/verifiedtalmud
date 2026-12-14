import VerifiedTalmud.Catalog
/-! 54b:3. The verse joins them in one statement, which compares them all to a menstruant. Rabbi Yona, the alternative author, is not linked. Liability at the initial stage applies to her, and by the comparison to all. -/
namespace Talmud.ForbiddenUnionsComparedToNidda
open Catalog

def words : List String := ["אלא", "אמר", "ר'", "יונה", "ואיתימא", "רב", "הונא", "בריה", "דרב", "יהושע", "אמר", "קרא", "(ויקרא", "יח,", "כט)", "כי", "כל", "אשר", "יעשה", "מכל", "התועבות", "האלה", "ונכרתו", "הנפשות", "העושות", "הוקשו", "כל", "העריות", "כולן", "לנדה", "מה", "נדה", "בהעראה", "אף", "כל", "בהעראה"]

abbrev initialStage (niddaRule compared : Bool) := niddaRule && compared

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 6).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 25).take 5 = ["הוקשו", "כל", "העריות", "כולן", "לנדה"]) ∧
    (initialStage true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 30).take 6 = ["מה", "נדה", "בהעראה", "אף", "כל", "בהעראה"]) ∧
    (initialStage n true = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ForbiddenUnionsComparedToNidda
