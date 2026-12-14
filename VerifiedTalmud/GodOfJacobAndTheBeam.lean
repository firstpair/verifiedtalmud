import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 64a:6–7. The verse says the God of Jacob and not the God of Abraham and Isaac. He learns that the owner of a beam should carry its thick part. The flag marks a meal at which a Torah scholar is present. -/
namespace Talmud.GodOfJacobAndTheBeam
open Catalog

def paragraph6 : List String := ["ואמר", "רבי", "אבין", "הלוי", "מאי", "דכתיב", "(תהלים", "כ,", "ב)", "יענך", "ה'", "ביום", "צרה", "ישגבך", "שם", "אלהי", "יעקב", "אלהי", "יעקב", "ולא", "אלהי", "אברהם", "ויצחק", "מכאן", "לבעל", "הקורה", "שיכנס", "בעביה", "של", "קורה:"]
def paragraph7 : List String := ["ואמר", "רבי", "אבין", "הלוי", "כל", "הנהנה", "מסעודה", "שתלמיד", "חכם", "שרוי", "בתוכה", "כאילו", "נהנה", "מזיו", "שכינה", "שנאמר", "(שמות", "יח,", "יב)", "ויבא", "אהרן", "וכל", "זקני", "ישראל", "לאכל", "לחם", "עם", "חותן", "משה", "לפני", "האלהים", "וכי", "לפני", "אלהים", "אכלו", "והלא", "לפני", "משה", "אכלו"]

def words : List String := paragraph6 ++ paragraph7
abbrev invoked (p : Person) : Bool := if p = «jacob» then true else false
abbrev likeDivineSplendour (scholarPresent : Bool) := scholarPresent

def inPassage (p : Person) : Bool :=
  if p = «rabbi-avin-halevi» then decide ((words.drop 2).take 3 = ["אבין", "הלוי", "מאי"]) else
  if p = «jacob» then decide ((words.drop 17).take 3 = ["אלהי", "יעקב", "ולא"]) else
  if p = «abraham» then decide ((words.drop 20).take 2 = ["אלהי", "אברהם"]) else
  if p = «aaron» then decide ((words.drop 49).take 2 = ["ויבא", "אהרן"]) else
  if p = «moses» then decide ((words.drop 57).take 2 = ["חותן", "משה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-avin-halevi» = true ∧
     inPassage «jacob» = true ∧
     inPassage «abraham» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     (words.drop 17).take 5 = ["אלהי", "יעקב", "ולא", "אלהי", "אברהם"]) ∧
    (invoked «jacob» = true ∧ invoked «abraham» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-avin-halevi» = true ∧
     inPassage «jacob» = true ∧
     inPassage «abraham» = true ∧
     inPassage «aaron» = true ∧
     inPassage «moses» = true ∧
     (words.drop 34).take 7 = ["כל", "הנהנה", "מסעודה", "שתלמיד", "חכם", "שרוי", "בתוכה"]) ∧
    (likeDivineSplendour s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.GodOfJacobAndTheBeam
