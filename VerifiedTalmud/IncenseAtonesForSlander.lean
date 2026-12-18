import VerifiedTalmud.Catalog
/-! 44a:5. The flag says whether the sin was done in secret. Slander: a secret thing for a secret deed. -/
namespace Talmud.IncenseAtonesForSlander
open Catalog

def words : List String := ["וקטורת", "מכפרת", "אין", "דהא", "תני", "ר'", "חנניא", "למדנו", "לקטורת", "שמכפרת", "שנאמר", "(במדבר", "יז,", "יב)", "ויתן", "את", "הקטורת", "ויכפר", "על", "העם", "ותנא", "דבי", "ר'", "ישמעאל", "על", "מה", "קטורת", "מכפרת", "על", "לשון", "הרע", "יבא", "דבר", "שבחשאי", "ויכפר", "על", "מעשה", "חשאי"]

abbrev atones2937 (secret : Bool) : Bool := secret

theorem textualCase  :
    ((words.drop 7).take 3 = ["למדנו", "לקטורת", "שמכפרת"]) ∧
    (atones2937 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 10 = ["על", "לשון", "הרע", "יבא", "דבר", "שבחשאי", "ויכפר", "על", "מעשה", "חשאי"]) ∧
    (atones2937 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncenseAtonesForSlander
