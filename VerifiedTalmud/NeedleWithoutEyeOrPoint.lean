import VerifiedTalmud.Catalog
/-! 52b:15–16. The first flag marks a missing eye, the second a missing point. With either gone the needle is pure. The first flag marks rust, the second that it impedes sewing. If it impedes sewing the needle is pure; if not, impure. -/
namespace Talmud.NeedleWithoutEyeOrPoint
open Catalog

def paragraph15 : List String := ["ולענין", "טומאה", "דא", "ודא", "אחת", "היא", "והתנן", "מחט", "שניטל", "חורה", "או", "עוקצה", "טהורה", "כי", "קאמר", "ליה", "בשלימה"]
def paragraph16 : List String := ["ובשלימה", "דא", "ודא", "אחת", "היא", "והתנן", "מחט", "שהעלתה", "חלודה", "אם", "מעכב", "את", "התפירה", "טהורה", "ואם", "לאו", "טמאה", "ואמרי", "דבי", "ר'", "ינאי", "והוא", "שרישומה", "ניכר", "כי", "קאמר", "ליה", "בשיפא", "קאמר", "לי'"]

def words : List String := paragraph15 ++ paragraph16
abbrev susceptible (eyeGone pointGone : Bool) : Bool := !(eyeGone || pointGone)
abbrev rustyImpure (rusted impedesSewing : Bool) : Bool := !(rusted && impedesSewing)

theorem textualCase (e p : Bool) :
    ((words.drop 7).take 6 = ["מחט", "שניטל", "חורה", "או", "עוקצה", "טהורה"]) ∧
    (susceptible e p = true ↔ e = false ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases p <;> decide

theorem consequence (r i : Bool) :
    ((words.drop 23).take 11 = ["מחט", "שהעלתה", "חלודה", "אם", "מעכב", "את", "התפירה", "טהורה", "ואם", "לאו", "טמאה"]) ∧
    (rustyImpure r i = false ↔ r = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases i <;> decide

end Talmud.NeedleWithoutEyeOrPoint
