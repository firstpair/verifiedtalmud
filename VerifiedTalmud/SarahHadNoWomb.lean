import VerifiedTalmud.Catalog
/-! 64b:1–2. The first flag marks one born without reproductive organs, the second that they were fashioned by God. The verse, after “the rock from where you were hewn”, shows that organs were fashioned for them, so they could bear. The first flag marks that she was barren, the second that she had no womb at all. Sarah was an aylonit: “she had no child” means she had not even a womb. Plain Rav Naḥman is rav-nachman-b-yaakov. -/
namespace Talmud.SarahHadNoWomb
open Catalog

def paragraph1 : List String := ["חוצבתם", "ואל", "מקבת", "בור", "נוקרתם", "וכתיב", "(ישעיהו", "נא,", "ב)", "הביטו", "אל", "אברהם", "אביכם", "ואל", "שרה", "תחוללכם"]
def paragraph2 : List String := ["אמר", "רב", "נחמן", "אמר", "רבה", "בר", "אבוה", "שרה", "אמנו", "אילונית", "היתה", "שנאמר", "(בראשית", "יא,", "ל)", "ותהי", "שרי", "עקרה", "אין", "לה", "ולד", "אפי'", "בית", "ולד", "אין", "לה"]

def words : List String := paragraph1 ++ paragraph2
abbrev couldBear (aylonit fashioned : Bool) : Bool := !aylonit || fashioned
abbrev noChild (barren noWomb : Bool) : Bool := barren || noWomb

def inPassage (p : Person) : Bool :=
  if p = «abraham» then decide ((words.drop 11).take 1 = ["אברהם"]) else
  if p = «sarah» then decide ((words.drop 14).take 1 = ["שרה"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 17).take 2 = ["רב", "נחמן"]) else
  if p = «rabbah-b-avuha» then decide ((words.drop 20).take 3 = ["רבה", "בר", "אבוה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 9).take 7 = ["הביטו", "אל", "אברהם", "אביכם", "ואל", "שרה", "תחוללכם"]) ∧
    (couldBear true f = f ∧ couldBear false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    (inPassage «abraham» = true ∧
     inPassage «sarah» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbah-b-avuha» = true ∧
     (words.drop 23).take 4 = ["שרה", "אמנו", "אילונית", "היתה"]) ∧
    (noChild b true = true ∧ noChild false false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SarahHadNoWomb
