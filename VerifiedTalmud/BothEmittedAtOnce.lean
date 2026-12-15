import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60a:14. If the man emits seed first, a female is born; if the woman first, a male (Leviticus 12:2). The flags mark the woman first and the man first. “Rabbi Yitzḥak son of Rav Ami” is taken to be the catalog’s Rav Yitzḥak bar Ami. Only where both emitted seed at once, so the sex is not yet fixed. -/
namespace Talmud.BothEmittedAtOnce
open Catalog

def words : List String := ["ומי", "מהני", "רחמי", "והא\"ר", "יצחק", "בריה", "דרב", "אמי", "איש", "מזריע", "תחלה", "יולדת", "נקבה", "אשה", "מזרעת", "תחלה", "יולדת", "זכר", "שנאמר", "(ויקרא", "יב,", "ב)", "אשה", "כי", "תזריע", "וילדה", "זכר", "הכא", "במאי", "עסקינן", "כגון", "שהזריעו", "שניהם", "בבת", "אחת:"]

abbrev bornMale (womanFirst manFirst : Bool) : Bool := womanFirst && !manFirst
abbrev prayerHelps (womanFirst manFirst : Bool) : Bool := womanFirst == manFirst

def inPassage (p : Person) : Bool :=
  if p = «rav-yitzhak-b-ami» then decide ((words.drop 4).take 4 = ["יצחק", "בריה", "דרב", "אמי"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-yitzhak-b-ami» = true ∧
     (words.drop 8).take 5 = ["איש", "מזריע", "תחלה", "יולדת", "נקבה"]) ∧
    (bornMale true false = true ∧ bornMale w true = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (w : Bool) :
    (inPassage «rav-yitzhak-b-ami» = true ∧
     (words.drop 30).take 5 = ["כגון", "שהזריעו", "שניהם", "בבת", "אחת:"]) ∧
    (prayerHelps true true = true ∧ prayerHelps w (!w) = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.BothEmittedAtOnce
