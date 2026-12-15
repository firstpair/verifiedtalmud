import VerifiedTalmud.Catalog
/-! 80a:2–3. The flags mark that the mother was an obligatory thanks offering and that the offspring was brought before the owner achieved atonement. Only then does it require loaves. The flag marks that the offering enhanced consecrated property. Rabbi Yoḥanan holds one achieves atonement with the enhancement of consecrated property; Abaye too struggled with the matter in the same way. -/
namespace Talmud.ThanksOfferingOffspringBeforeAtonement
open Catalog

def paragraph2 : List String := ["אלא", "אולד", "תודה", "נדבה", "בין", "לפני", "כפרה", "בין", "לאחר", "כפרה", "אין", "טעונין", "לחם", "מותר", "דתודה", "היא", "אלא", "אולד", "תודה", "חובה", "לפני", "כפרה", "טעון", "לחם", "לאחר", "כפרה", "אין", "טעון", "לחם"]
def paragraph3 : List String := ["מאי", "קמ\"ל", "דקסבר", "ר'", "יוחנן", "אדם", "מתכפר", "בשבח", "הקדש", "הוי", "בה", "נמי", "אביי", "כי", "האי", "גוונא"]

def words : List String := paragraph2 ++ paragraph3
abbrev needsBread (obligatory beforeAtonement : Bool) : Bool := obligatory && beforeAtonement
abbrev atonesWithEnhancement (p : Person) (enhanced : Bool) : Bool := decide (p = «rabbi-yochanan-b-napacha») && enhanced
abbrev hesitated (p : Person) (sameDifficulty : Bool) : Bool := decide (p = «abaye») && sameDifficulty

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 2 = ["ר'", "יוחנן"]) else
  if p = «abaye» then decide ((words.drop 41).take 1 = ["אביי"]) else
  false

theorem textualCase (o b : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 16).take 13 = ["אלא", "אולד", "תודה", "חובה", "לפני", "כפרה", "טעון", "לחם", "לאחר", "כפרה", "אין", "טעון", "לחם"]) ∧
    (needsBread o b = true ↔ o = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases b <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 31).take 14 = ["דקסבר", "ר'", "יוחנן", "אדם", "מתכפר", "בשבח", "הקדש", "הוי", "בה", "נמי", "אביי", "כי", "האי", "גוונא"]) ∧
    ((atonesWithEnhancement «rabbi-yochanan-b-napacha» e = true ↔ e = true) ∧ hesitated «abaye» true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThanksOfferingOffspringBeforeAtonement
