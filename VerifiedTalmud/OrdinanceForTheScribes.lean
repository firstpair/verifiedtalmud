import VerifiedTalmud.Catalog
/-! 26a:12–13. The flags mark that the last clause is attributed to Rabbi Elazar and that both clauses share one author. Without Shmuel one would infer a different author for the first clause. The flags mark that the text is the essential part of the bill and that the scribes’ ordinance applies. Only the standard part may be written in advance. The Rabbi Yonatan who explains it is not named, since the catalog entry conflates the Tanna and the Amora. -/
namespace Talmud.OrdinanceForTheScribes
open Catalog

def paragraph12 : List String := ["ואי", "אשמעי'", "בההיא", "ההיא", "נמי", "איכא", "לאוקמה", "כר\"א", "אבל", "הא", "אימא", "מדסיפא", "ר\"א", "הוי", "רישא", "לאו", "ר\"א", "צריכא:"]
def paragraph13 : List String := ["מפני", "התקנה:", "מאי", "תקנה", "אמר", "ר'", "יונתן", "מפני", "תקנת", "סופר", "ור\"א", "היא", "דאמר", "עדי", "מסירה", "כרתי", "ובדין", "הוא", "דאפי'", "טופס", "נמי", "לא", "לכתוב", "ומשום", "תקנת", "סופרים", "שרו", "רבנן"]

def words : List String := paragraph12 ++ paragraph13
abbrev firstIsElazar (lastNamed sameAuthor : Bool) : Bool := sameAuthor || !lastNamed
abbrev mayPrewrite (essentialPart scribeOrdinance : Bool) : Bool := !essentialPart && scribeOrdinance

theorem textualCase (s : Bool) :
    ((words.drop 8).take 4 = ["אבל", "הא", "אימא", "מדסיפא"]) ∧
    (firstIsElazar true false = false ∧ firstIsElazar false s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (e s : Bool) :
    ((words.drop 25).take 3 = ["מפני", "תקנת", "סופר"]) ∧
    (mayPrewrite false true = true ∧ (mayPrewrite e s = true → e = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> decide

end Talmud.OrdinanceForTheScribes
