import VerifiedTalmud.Catalog
/-! 75b:3. The first flag marks an animal with firstborn status, the second Beit Shammai’s view. On that view it may not be fed to the impure. The first flag marks whether the substitute takes the firstborn’s status, which is Rami bar Ḥama’s question; on Beit Shammai’s view the answer decides the rule. -/
namespace Talmud.FirstbornAndItsSubstituteForTheImpure
open Catalog

def words : List String := ["נתערבו", "בבכור", "ומעשר", "כו':", "אמר", "רמי", "בר", "חמא", "בכור", "לב\"ש", "אין", "מאכילין", "לנדות", "תמורתו", "מהו"]

abbrev mayFeedImpure (firstbornStatus shammaiView : Bool) : Bool := !(firstbornStatus && shammaiView)

def inPassage (p : Person) : Bool :=
  if p = «rami-b-hama» then decide ((words.drop 5).take 3 = ["רמי", "בר", "חמא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 10).take 3 = ["אין", "מאכילין", "לנדות"]) ∧
    (mayFeedImpure true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (t : Bool) :
    (inPassage «rami-b-hama» = true ∧
     (words.drop 13).take 2 = ["תמורתו", "מהו"]) ∧
    (mayFeedImpure t true = !t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.FirstbornAndItsSubstituteForTheImpure
