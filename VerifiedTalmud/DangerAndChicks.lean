import VerifiedTalmud.Catalog
/-! 128b:1–2. The flag says whether there is danger. One may overturn a basket. -/
namespace Talmud.DangerAndChicks
open Catalog

def paragraph1 : List String := ["בשר", "תפוח", "מפני", "שהוא", "מאכל", "לחיה", "מים", "מגולין", "מפני", "שהן", "ראויין", "לחתול", "רשב\"ג", "אומר", "כל", "עצמן", "אסור", "לשהותן", "מפני", "הסכנה:"]
def paragraph2 : List String := ["מתני׳", "כופין", "את", "הסל", "לפני", "האפרוחים", "כדי", "שיעלו", "וירדו", "תרנגולת", "שברחה", "דוחין", "אותה", "עד", "שתכנס"]

def words : List String := paragraph1 ++ paragraph2
abbrev keep3523 (danger : Bool) : Bool := !danger

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 12).take 2 = ["רשב\"ג", "אומר"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 12).take 8 = ["רשב\"ג", "אומר", "כל", "עצמן", "אסור", "לשהותן", "מפני", "הסכנה:"]) ∧
    (keep3523 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 21).take 5 = ["כופין", "את", "הסל", "לפני", "האפרוחים"]) ∧
    (keep3523 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DangerAndChicks
