import VerifiedTalmud.Catalog
/-! 31a:1–4. First flag: the group is commanded; second: it performs the act. Jews are commanded and go up; Samaritans are commanded but do not, so they are permitted. The same flags. Abaye reads the mishna as counting those who are both commanded and perform; gentiles who rest perform but are not commanded. -/
namespace Talmud.CommandedAndPerforming
open Catalog

def paragraph1 : List String := ["מתני׳", "הנודר", "משובתי", "שַבָּת", "אסור", "בישראל", "ואסור", "בכותים", "מאוכלי", "שום", "אסור", "בישראל", "ואסור", "בכותים", "מעולי", "ירושלים", "אסור", "בישראל", "ומותר", "בכותים"]
def paragraph2 : List String := ["גמ׳", "מאי", "שובתי", "שבת", "אילימא", "ממקיימי", "שבת", "מאי", "איריא", "בכותים", "אפילו", "נוכרים", "נמי", "אלא", "ממצווים", "על", "השבת"]
def paragraph3 : List String := ["אי", "הכי", "אימא", "סיפא", "מעולי", "ירושלים", "אסור", "בישראל", "ומותר", "בכותים", "אמאי", "והא", "מצווים", "נינהו"]
def paragraph4 : List String := ["אמר", "אביי", "מצווה", "ועושה", "קתני", "בתרתי", "בבי", "קמייתא", "ישראל", "וכותים", "מצווין", "ועושין", "נוכרים", "ההוא", "דעבדי", "עושין", "ואינם", "מצווין", "בעולי", "ירושלים", "ישראל", "מצווין", "ועושין", "כותים", "מצווין", "ואינם", "עושין"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev included (commanded performs : Bool) : Bool := commanded && performs

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 52).take 1 = ["אביי"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 14).take 6 = ["מעולי", "ירושלים", "אסור", "בישראל", "ומותר", "בכותים"]) ∧
    (included true true = true ∧ included true false = false ∧ included false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 63).take 6 = ["נוכרים", "ההוא", "דעבדי", "עושין", "ואינם", "מצווין"]) ∧
    (included false true = false ∧ included c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.CommandedAndPerforming
