import VerifiedTalmud.Catalog
/-! 5b:1–2. The first flag marks suspicion of a conspiracy, the second that the first set was already executed before the further sets came. Rabbi Abbahu reads the case as one where they had already been killed; the Gemara objects that what was, was. The number counts the sets of witnesses rendered conspiring. By Rava’s reading of the tanna, one set is executed and more are not; the Gemara leaves the reading difficult, since the text says “only”. -/
namespace Talmud.OnlyOneSetOfConspiringWitnesses
open Catalog

def paragraph1 : List String := ["אי", "איסטטית", "היא", "זו", "אפי'", "כת", "ראשונה", "נמי", "לא", "אמר", "ר'", "אבהו", "שקדמו", "והרגו"]
def paragraph2 : List String := ["מאי", "דהוה", "הוה", "אלא", "אמר", "רבא", "הכי", "קאמר", "אם", "אינה", "אלא", "כת", "אחת", "נהרגת", "אי", "איכא", "טפי", "אין", "נהרגין", "הא", "בלבד", "קאמר", "קשיא"]

def words : List String := paragraph1 ++ paragraph2
abbrev firstSetExecuted (conspiracySuspected alreadyKilled : Bool) := !conspiracySuspected || alreadyKilled
abbrev executedWhen (sets : Nat) : Bool := sets = 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 9).take 3 = ["אמר", "ר'", "אבהו"]) else
  if p = «rava» then decide ((words.drop 18).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rava» = true ∧
     (words.drop 12).take 2 = ["שקדמו", "והרגו"]) ∧
    (firstSetExecuted true true = true ∧ firstSetExecuted true false = false ∧ firstSetExecuted false k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (inPassage «rabbi-abahu» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 6 = ["אם", "אינה", "אלא", "כת", "אחת", "נהרגת"]) ∧
    (executedWhen 1 = true ∧ executedWhen 2 = false ∧ executedWhen 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OnlyOneSetOfConspiringWitnesses
