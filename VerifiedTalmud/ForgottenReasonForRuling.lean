import VerifiedTalmud.Catalog
/-! 6b:12–13. The flags mark an unwitting ruling and an unwitting act that follows it. Abaye’s case: at the time of the act he says that he acts on his ruling. The second flag records that reliance. -/
namespace Talmud.ForgottenReasonForRuling
open Catalog

def paragraph12 : List String := ["גמ׳", "שוגג", "ועשה", "שוגג", "מביא", "פר", "פשיטא"]
def paragraph13 : List String := ["אמר", "אביי", "הכא", "במאי", "עסקינן", "כגון", "שהורה", "ושכח", "מאיזה", "טעם", "הורה", "ובשעה", "שטעה", "אמר", "הריני", "עושה", "על", "דעת", "הוראתו", "דמהו", "דתימא", "כיון", "דאילו", "מתידע", "ליה", "[שמא]", "הדר", "ביה", "כמזיד", "דמי", "ולא", "לחייב", "קמ\"ל:"]

def words : List String := paragraph12 ++ paragraph13
abbrev bringsBull (ruledUnwittingly actedUnwittingly : Bool) := ruledUnwittingly && actedUnwittingly
abbrev countedUnwitting (forgotReason reliedOnRuling : Bool) := !forgotReason || reliedOnRuling

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 8).take 1 = ["אביי"]) else
  false

theorem textualCase (r a : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 5 = ["שוגג", "ועשה", "שוגג", "מביא", "פר"]) ∧
    (bringsBull r a = true ↔ r = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases a <;> decide

theorem consequence (r : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 12).take 6 = ["כגון", "שהורה", "ושכח", "מאיזה", "טעם", "הורה"]) ∧
    (countedUnwitting true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ForgottenReasonForRuling
