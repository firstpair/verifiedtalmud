import VerifiedTalmud.Catalog
/-! 15a:9–10. The flags mark comparing disqualified sacrifices to the gazelle and extending that comparison to every law. Then, as for a gazelle, the ban on slaughtering an animal and its offspring on one day would not apply; without the extension it does. The flags mark comparing them to non-sacred animals and comparing them to sacrifices. Abaye: either comparison makes the ban apply, so the analogy cannot remove it. -/
namespace Talmud.GazelleAnalogyForDisqualifiedSacrifices
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "רב", "פפא", "לאביי", "אי", "מה", "צבי", "ואיל", "אין", "אותו", "ואת", "בנו", "נוהג", "בהן", "אף", "פסולי", "המוקדשין", "אין", "אותו", "ואת", "בנו", "נוהג", "בו"]
def paragraph10 : List String := ["א\"ל", "למאי", "מדמית", "להו", "אי", "לחולין", "אותו", "ואת", "בנו", "נוהג", "בו", "ואי", "לקדשים", "אותו", "ואת", "בנו", "נוהג", "בו"]

def words : List String := paragraph9 ++ paragraph10
abbrev pappaInference (likeGazelle analogyExtends : Bool) := !(likeGazelle && analogyExtends)
abbrev motherOffspringApplies (likeHullin likeSacred : Bool) := likeHullin || likeSacred

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 2).take 2 = ["רב", "פפא"]) else
  if p = «abaye» then decide ((words.drop 4).take 1 = ["לאביי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 15).take 9 = ["אף", "פסולי", "המוקדשין", "אין", "אותו", "ואת", "בנו", "נוהג", "בו"]) ∧
    (pappaInference true true = false ∧ pappaInference false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (h s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 28).take 14 = ["אי", "לחולין", "אותו", "ואת", "בנו", "נוהג", "בו", "ואי", "לקדשים", "אותו", "ואת", "בנו", "נוהג", "בו"]) ∧
    (motherOffspringApplies true s = true ∧ motherOffspringApplies h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases s <;> decide

end Talmud.GazelleAnalogyForDisqualifiedSacrifices
