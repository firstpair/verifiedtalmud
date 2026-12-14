import VerifiedTalmud.Catalog
/-! 63b:1–2. The first flag marks obeying the Sages of Eretz Yisrael, the second building a rival altar abroad; those who do the latter and disobey deny the God of Israel. The men named Ahia and Ḥananya in the warning are not identified. They wept and declared that they do have a share, by obeying. -/
namespace Talmud.ShareInTheGodOfIsrael
open Catalog

def paragraph1 : List String := ["ואמרו", "לאחינו", "שבגולה", "אם", "שומעין", "מוטב", "ואם", "לאו", "יעלו", "להר", "אחיה", "יבנה", "מזבח", "חנניה", "ינגן", "בכנור", "ויכפרו", "כולם", "ויאמרו", "אין", "להם", "חלק", "באלהי", "ישראל"]
def paragraph2 : List String := ["מיד", "געו", "כל", "העם", "בבכיה", "ואמרו", "חס", "ושלום", "יש", "לנו", "חלק", "באלהי", "ישראל"]

def words : List String := paragraph1 ++ paragraph2
abbrev haveShare (obeySages rivalAltar : Bool) : Bool := obeySages || !rivalAltar

theorem textualCase  :
    ((words.drop 3).take 3 = ["אם", "שומעין", "מוטב"]) ∧
    (haveShare true false = true ∧ haveShare false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["חס", "ושלום", "יש", "לנו", "חלק", "באלהי", "ישראל"]) ∧
    (haveShare true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShareInTheGodOfIsrael
