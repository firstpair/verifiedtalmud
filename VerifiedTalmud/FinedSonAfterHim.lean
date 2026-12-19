import VerifiedTalmud.Catalog
/-! 13a:1–2. Son fined after. Daily removal from mitzvot. -/
namespace Talmud.FinedSonAfterHim
open Catalog

def paragraph1 : List String := ["צרם", "אזן", "בכור", "קנסו", "בנו", "אחריו", "משום", "דאיסורא", "דאורייתא"]
def paragraph2 : List String := ["ואם", "תמצי", "לומר", "מכר", "עבדו", "לעובד", "כוכבים", "ומת", "קנסו", "בנו", "אחריו", "משום", "דכל", "יומא", "מפקע", "ליה", "ממצות"]

def words : List String := paragraph1 ++ paragraph2
abbrev fined4059 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 6 = ["צרם", "אזן", "בכור", "קנסו", "בנו", "אחריו"]) ∧
    (fined4059 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 20).take 6 = ["משום", "דכל", "יומא", "מפקע", "ליה", "ממצות"]) ∧
    (fined4059 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FinedSonAfterHim
