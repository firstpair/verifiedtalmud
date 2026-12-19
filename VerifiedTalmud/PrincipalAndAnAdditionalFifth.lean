import VerifiedTalmud.Catalog
/-! 31b:10–11. Take the assessed principal and its statutory supplement as inputs without assuming a valuation method. The deliberate case carries no payment here, including no fuel valuation. The cited mishna includes eating, drinking and anointing regardless of purity. Test the first payment, with a separate potential obligation on later use of the supplement outside that amount. -/
namespace Talmud.PrincipalAndAnAdditionalFifth
open Catalog

def paragraph10 : List String := ["מתני׳", "האוכל", "תרומת", "חמץ", "בפסח", "בשוגג", "משלם", "קרן", "וחומש", "במזיד", "פטור", "מתשלומין", "ומדמי", "עצים:"]
def paragraph11 : List String := ["גמ׳", "תנן", "התם", "האוכל", "תרומה", "בשוגג", "משלם", "קרן", "וחומש", "אחד", "האוכל", "ואחד", "השותה"]

def words : List String := paragraph10 ++ paragraph11
def context32ap1 : List String := ["ואחד", "הסך", "אחד", "תרומה", "טמאה", "ואחד", "תרומה", "טהורה", "משלם", "חומש", "וחומשא", "דחומשא"]
inductive Use where
  | eat | drink | anoint
  deriving DecidableEq
def liability (unwitting : Bool) (base extra : Nat) := if unwitting then base + extra else 0
def ordinary (u : Use) (pure : Bool) (base extra : Nat) :=
  match u, pure with
  | .eat, _ | .drink, _ | .anoint, _ => base + extra

theorem textualCase (p f : Nat) :
    ((words.drop 1).take 13 = ["האוכל", "תרומת", "חמץ", "בפסח", "בשוגג", "משלם", "קרן", "וחומש", "במזיד", "פטור", "מתשלומין", "ומדמי", "עצים:"]) ∧
    (liability true p f > liability false p f ↔ 0 < p ∨ 0 < f) := by
  refine ⟨by decide, ?_⟩
  simp [liability]
  omega

theorem consequence (u : Use) (pure : Bool) (p f : Nat) :
    ((words.drop 17).take 10 = ["האוכל", "תרומה", "בשוגג", "משלם", "קרן", "וחומש", "אחד", "האוכל", "ואחד", "השותה"]) ∧
    (((context32ap1.drop 0).take 12 = ["ואחד", "הסך", "אחד", "תרומה", "טמאה", "ואחד", "תרומה", "טהורה", "משלם", "חומש", "וחומשא", "דחומשא"]) ∧ (ordinary u pure p f = liability true p f)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases u <;> rfl

end Talmud.PrincipalAndAnAdditionalFifth
