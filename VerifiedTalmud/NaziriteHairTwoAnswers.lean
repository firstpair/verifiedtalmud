import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 34a:3–6. A true flag marks an impure nazirite, whose hair is buried. A true flag marks hair woven into a sack, which is burned. Loose hair is the other case. -/
namespace Talmud.NaziriteHairTwoAnswers
open Catalog

def paragraph3 : List String := ["גמ׳", "שער", "הנזיר", "יקבר", "רמי", "ליה", "טבי", "לרב", "נחמן", "תנן", "שער", "הנזיר", "יקבר", "ורמינהו", "האורג", "מלא", "הסיט", "מצמר", "בכור", "[בבגד]", "ידלק", "הבגד", "משער", "הנזיר", "ופטר", "חמור", "בשק", "ידלק", "השק"]
def paragraph4 : List String := ["א\"ל", "כאן", "בנזיר", "טמא", "כאן", "בנזיר", "טהור"]
def paragraph5 : List String := ["אמר", "ליה", "שנית", "נזיר", "אנזיר", "פטר", "חמור", "אפטר", "חמור", "קשיא", "אישתיק", "ולא", "אמר", "ליה", "ולא", "מידי", "אמר", "ליה", "מידי", "שמיע", "לך", "בהא", "אמר", "ליה", "הכי", "אמר", "רב", "ששת", "כאן", "בשק", "כאן", "בשער"]
def paragraph6 : List String := ["איתמר", "נמי", "אמר", "רבי", "יוסי", "ברבי", "חנינא", "כאן", "בשק", "כאן", "בשער", "רבי", "אלעזר", "אמר", "כאן", "בנזיר", "טהור", "כאן", "בנזיר", "טמא"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6
abbrev buried (impure : Bool) := impure
abbrev burned (sack : Bool) := sack

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 8).take 1 = ["נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 63).take 1 = ["ששת"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 72).take 3 = ["יוסי", "ברבי", "חנינא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «tavi-temurah-34a» then decide ((paragraph3.drop 4).take 3 = ["רמי", "ליה", "טבי"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((paragraph6.drop 11).take 4 = ["רבי", "אלעזר", "אמר", "כאן"]) else
  false

theorem textualCase (a b : Bool) :
    (participant «tavi-temurah-34a» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 30).take 6 = ["כאן", "בנזיר", "טמא", "כאן", "בנזיר", "טהור"]) ∧
    (buried a ≠ buried b ↔ a ≠ b)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (s : Bool) :
    (participant «tavi-temurah-34a» = true ∧
     participant «rabbi-elazar-b-pedat» = true) ∧
    ((inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     (words.drop 64).take 4 = ["כאן", "בשק", "כאן", "בשער"]) ∧
    (burned s = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NaziriteHairTwoAnswers
