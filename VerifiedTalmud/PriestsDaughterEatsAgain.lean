import VerifiedTalmud.Catalog
/-! 87a:3–4. The flags mark that her non-priestly husband is gone and that she has living seed from him. When her son from the Levite dies she returns to eat teruma. The flags mark Rabbi Akiva’s view and that the whole phrase is superfluous. Rabbi Abba in Rav’s name derives it from “and a daughter”; even the Rabbis agree, since the phrase is extra. -/
namespace Talmud.PriestsDaughterEatsAgain
open Catalog

def paragraph3 : List String := ["גמ׳", "מת", "בנה", "מלוי", "תאכל", "בתרומה", "דהדרא", "אכלה", "משום", "בנה", "מנלן", "אמר", "ר'", "אבא", "אמר", "רב", "בת", "ובת"]
def paragraph4 : List String := ["כמאן", "כר\"ע", "דדריש", "ווי", "אפילו", "תימא", "רבנן", "כולא", "ובת", "קרא", "יתירא", "הוא"]

def words : List String := paragraph3 ++ paragraph4
abbrev eatsTerumaAgain (husbandGone hasSeed : Bool) : Bool := husbandGone && !hasSeed
abbrev derivedFromVav (akivaView extraVerse : Bool) : Bool := akivaView || extraVerse

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 13).take 1 = ["אבא"]) else
  if p = «rav» then decide ((words.drop 15).take 1 = ["רב"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 1).take 5 = ["מת", "בנה", "מלוי", "תאכל", "בתרומה"]) ∧
    (eatsTerumaAgain true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav» = true ∧
     (words.drop 22).take 8 = ["אפילו", "תימא", "רבנן", "כולא", "ובת", "קרא", "יתירא", "הוא"]) ∧
    (derivedFromVav false true = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PriestsDaughterEatsAgain
