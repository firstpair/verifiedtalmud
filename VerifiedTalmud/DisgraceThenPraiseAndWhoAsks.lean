import VerifiedTalmud.Catalog
/-! 116a:7–8. He begins with disgrace and ends with praise; both are needed, the second flag marks the praise. The son asks first; failing him the wife; failing her the man asks himself. The numbers rank the three. -/
namespace Talmud.DisgraceThenPraiseAndWhoAsks
open Catalog

def paragraph7 : List String := ["ולפי", "דעתו", "של", "בן", "אביו", "מלמדו", "מתחיל", "בגנות", "ומסיים", "בשבח", "ודורש", "(דברים", "כו,", "ה)", "מארמי", "אובד", "אבי", "עד", "שיגמור", "כל", "הפרשה", "כולה:"]
def paragraph8 : List String := ["גמ׳", "ת\"ר", "חכם", "בנו", "שואלו", "ואם", "אינו", "חכם", "אשתו", "שואלתו", "ואם", "לאו", "הוא", "שואל", "לעצמו", "ואפילו", "שני", "תלמידי", "חכמים", "שיודעין", "בהלכות", "הפסח", "שואלין", "זה", "לזה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev properOrder (beginsDisgrace endsPraise : Bool) := beginsDisgrace && endsPraise
abbrev asker (sonWise hasWife : Bool) : Nat := if sonWise then 1 else if hasWife then 2 else 3

theorem textualCase (e : Bool) :
    ((words.drop 6).take 4 = ["מתחיל", "בגנות", "ומסיים", "בשבח"]) ∧
    (properOrder true e = e ∧ properOrder false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 27).take 10 = ["ואם", "אינו", "חכם", "אשתו", "שואלתו", "ואם", "לאו", "הוא", "שואל", "לעצמו"]) ∧
    (asker false true = 2 ∧ asker false false = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DisgraceThenPraiseAndWhoAsks
