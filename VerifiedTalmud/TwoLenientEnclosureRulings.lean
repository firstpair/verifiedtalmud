import VerifiedTalmud.Catalog
/-! 23b:11–12. The flags record which rulings are accepted, whether the enclosure has a watchman’s booth or dwelling, and whether it is long and narrow. Without Rabbi Akiva’s ruling a dwelling is needed. Without Rabbi Yose’s ruling a long and narrow enclosure is excluded. With both rulings neither condition is needed. -/
namespace Talmud.TwoLenientEnclosureRulings
open Catalog

def paragraph11 : List String := ["ותרוייהו", "לקולא", "וצריכא", "דאי", "אשמעינן", "הלכה", "כרבי", "יוסי", "הוה", "אמינא", "עד", "דאיכא", "שומירה", "או", "בית", "דירה", "קמ\"ל", "הלכה", "כר'", "עקיבא"]
def paragraph12 : List String := ["ואי", "אשמעינן", "הלכה", "כר\"ע", "הוה", "אמינא", "דאריך", "וקטין", "לא", "קמ\"ל", "הלכה", "כר'", "יוסי"]

def words : List String := paragraph11 ++ paragraph12
abbrev mayCarry (likeAkiva likeYose hasDwelling longNarrow : Bool) := (hasDwelling || likeAkiva) && (!longNarrow || likeYose)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 7).take 1 = ["יוסי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 19).take 1 = ["עקיבא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 10).take 6 = ["עד", "דאיכא", "שומירה", "או", "בית", "דירה"]) ∧
    (mayCarry false true d false = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d n : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 26).take 3 = ["דאריך", "וקטין", "לא"]) ∧
    (mayCarry true false d true = false ∧ mayCarry true true d n = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.TwoLenientEnclosureRulings
