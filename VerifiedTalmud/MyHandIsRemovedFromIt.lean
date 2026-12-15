import VerifiedTalmud.Catalog
/-! 24b:1–2. The first flag marks that the giver keeps it, the second that the recipient refused. On the Gemara’s answer the giver does not keep it, so anyone who takes it acquires it. He removes himself from dealings, not from the field, so he has said nothing. -/
namespace Talmud.MyHandIsRemovedFromIt
open Catalog

def paragraph1 : List String := ["מאי", "לאו", "דבריו", "קיימין", "דהדרא", "למרה", "לא", "דבריו", "קיימין", "והוא", "נמי", "לא", "קני", "לה", "וכל", "המחזיק", "בה", "זכה", "בה"]
def paragraph2 : List String := ["מיתיבי", "האומר", "לחבירו", "דין", "ודברים", "אין", "לי", "על", "שדה", "זו", "אין", "לי", "עסק", "בה", "וידי", "מסולקת", "הימנה", "לא", "אמר", "כלום", "והא", "ידי", "מסולקת", "הימנה", "כאי", "אפשי", "דמי", "וקתני", "לא", "אמר", "כלום"]

def words : List String := paragraph1 ++ paragraph2
abbrev anyoneAcquires (formerOwnerKeeps recipientRefused : Bool) : Bool := recipientRefused && !formerOwnerKeeps
abbrev renounced (_fromDealings fromField : Bool) : Bool := fromField

theorem textualCase (r : Bool) :
    ((words.drop 14).take 5 = ["וכל", "המחזיק", "בה", "זכה", "בה"]) ∧
    (anyoneAcquires false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    ((words.drop 33).take 6 = ["וידי", "מסולקת", "הימנה", "לא", "אמר", "כלום"]) ∧
    (renounced true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MyHandIsRemovedFromIt
