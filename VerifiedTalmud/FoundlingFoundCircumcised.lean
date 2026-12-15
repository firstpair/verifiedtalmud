import VerifiedTalmud.Catalog
/-! 73a:18. He speaks of an abandoned child who was found circumcised; the flags mark that the child was found and that he was circumcised. Rava bar Rav Huna (רבא בר רב הונא) has no catalog entry; the catalog has rabbah-b-rav-huna (רבה), and the spellings are not identified here. The ruling that follows in 73a:19 is that such a child is not a foundling of doubtful lineage, since parents who circumcised him did not abandon him to die; the model marks doubt only for an abandoned child who was not circumcised. -/
namespace Talmud.FoundlingFoundCircumcised
open Catalog

def words : List String := ["אמר", "רבא", "בר", "רב", "הונא", "מצאו", "מהול"]

abbrev openingCase (found circumcised : Bool) : Bool := found && circumcised
abbrev foundlingDoubt (abandoned circumcised : Bool) : Bool := abandoned && !circumcised

theorem textualCase (f : Bool) :
    ((words.drop 5).take 2 = ["מצאו", "מהול"]) ∧
    (openingCase true true = true ∧ openingCase f false = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a : Bool) :
    ((words.drop 0).take 5 = ["אמר", "רבא", "בר", "רב", "הונא"]) ∧
    (foundlingDoubt true false = true ∧ foundlingDoubt a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.FoundlingFoundCircumcised
