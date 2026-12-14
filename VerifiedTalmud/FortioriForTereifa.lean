import VerifiedTalmud.Catalog
/-! 6a:2–4. The first flag marks that the sources share a feature the tereifa also has, the second that the shared feature is refuted. Fat and blood answer the objection from pinching, and pinching answers the one from fat and blood. Their common element is that their mitzva is so; this refutes the inference to a tereifa. -/
namespace Talmud.FortioriForTereifa
open Catalog

def paragraph2 : List String := ["רב", "שישא", "בריה", "דרב", "אידי", "אמר", "משום", "דאיכא", "למימר", "ליהדר", "דינא", "ותיתי", "במה", "הצד", "מה", "למליקה", "שכן", "קדושתה", "אוסרתה", "חלב", "ודם", "יוכיחו"]
def paragraph3 : List String := ["מה", "לחלב", "ודם", "שכן", "באים", "מכלל", "היתר", "מליקה", "תוכיח"]
def paragraph4 : List String := ["וחזר", "הדין", "לא", "ראי", "זה", "כראי", "זה", "ולא", "ראי", "זה", "כראי", "זה", "הצד", "השוה", "שבהן", "שאסורין", "להדיוט", "ומותרין", "לגבוה", "אף", "אני", "אביא", "טרפה", "אף", "על", "פי", "שאסורה", "להדיוט", "תהא", "מותרת", "לגבוה", "מה", "להצד", "השוה", "שבהן", "שכן", "מצותה", "בכך"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev permittedAbove (sharedFeature refuted : Bool) := sharedFeature && !refuted

def inPassage (p : Person) : Bool :=
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 0).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 19).take 3 = ["חלב", "ודם", "יוכיחו"]) ∧
    (permittedAbove true false = true ∧ permittedAbove false r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 66).take 3 = ["שכן", "מצותה", "בכך"]) ∧
    (permittedAbove s true = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FortioriForTereifa
