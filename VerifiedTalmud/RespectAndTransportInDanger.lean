import VerifiedTalmud.Catalog
/-! 18a:10–11. In this specific saddlebags case, in the absence of danger both readings prohibit sitting above either burden. The final clause extends the exception in danger. Only there can the two readings differ for a scroll. -/
namespace Talmud.RespectAndTransportInDanger
open Catalog

def paragraph10 : List String := ["ת\"ר", "המוליך", "עצמות", "ממקום", "למקום", "הרי", "זה", "לא", "יתנם", "בדסקיא", "ויתנם", "על", "גבי", "חמור", "וירכב", "עליהם", "מפני", "שנוהג", "בהם", "מנהג", "בזיון", "ואם", "היה", "מתירא", "מפני", "נכרים", "ומפני", "לסטים", "מותר", "וכדרך", "שאמרו", "בעצמות", "כך", "אמרו", "בספר", "תורה"]
def paragraph11 : List String := ["אהייא", "אילימא", "ארישא", "פשיטא", "מי", "גרע", "ספר", "תורה", "מעצמות", "אלא", "אסיפא:"]

def words : List String := paragraph10 ++ paragraph11
inductive Burden where
  | remains | scroll
  deriving DecidableEq
def mayRideOver (extendException : Bool) (b : Burden) (risk : Bool) :=
  risk && (decide (b = .remains) || extendException)

theorem textualCase (ext : Bool) (b : Burden) :
    ((words.drop 7).take 3 = ["לא", "יתנם", "בדסקיא"] ∧
     (words.drop 16).take 5 = ["מפני", "שנוהג", "בהם", "מנהג", "בזיון"] ∧
     (words.drop 21).take 8 = ["ואם", "היה", "מתירא", "מפני", "נכרים", "ומפני", "לסטים", "מותר"]) ∧
    (mayRideOver ext b false = false) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (risk : Bool) :
    ((words.drop 29).take 7 = ["וכדרך", "שאמרו", "בעצמות", "כך", "אמרו", "בספר", "תורה"] ∧
     (words.drop 39).take 8 = ["פשיטא", "מי", "גרע", "ספר", "תורה", "מעצמות", "אלא", "אסיפא:"]) ∧
    (mayRideOver true .scroll risk ≠ mayRideOver false .scroll risk ↔ risk = true) := by
  refine ⟨by decide, ?_⟩
  cases risk <;> decide

end Talmud.RespectAndTransportInDanger
