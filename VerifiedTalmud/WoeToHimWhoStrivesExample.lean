import VerifiedTalmud.Catalog
/-! 4:5:4. Rav. The cited words give only his example; the rule it illustrates, about how far a reader continues in a section, is in the preceding paragraph and outside the cited range. The first flag says the verse opens with “woe”, the second that it is from a prophet. “Woe to him who strives with his Maker” (Isaiah 45:9), a prophetic verse opening with woe. Only the two features stated in the verse are modeled. -/
namespace Talmud.WoeToHimWhoStrivesExample
open Catalog

def words : List String := ["רַב", "אָמַר.", "כְּגוֹן", "הוֹי", "רָב", "אֶת", "יוֹצְרוֹ."]

abbrev exampleOf (opensWithWoe fromProphet : Bool) : Bool := opensWithWoe && fromProphet

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רַב", "אָמַר."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 0).take 2 = ["רַב", "אָמַר."]) ∧
    (exampleOf true true = true ∧ exampleOf w false = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav» = true ∧
     (words.drop 2).take 5 = ["כְּגוֹן", "הוֹי", "רָב", "אֶת", "יוֹצְרוֹ."]) ∧
    (exampleOf false p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.WoeToHimWhoStrivesExample
