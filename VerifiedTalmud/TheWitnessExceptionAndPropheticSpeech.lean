import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 89a:10–11, 89a:22. Assume entry into the marriage and false testimony against the pair. The witnesses follow the paramour’s penalty. The woman’s differs only in the priestly exception, independent of prior consummation. Restrict the input to precisely one of two examples. The prophets of Baal exemplify idolatrous prophecy, Jonah suppression. The baraita places them on opposite sides of the human and heavenly division. -/
namespace Talmud.TheWitnessExceptionAndPropheticSpeech
open Catalog

def paragraph10 : List String := ["הבא", "על", "אשת", "איש", "כיון", "שנכנסה", "לרשות", "הבעל", "לנשואין", "אע\"פ", "שלא", "נבעלה", "הבא", "עליה", "הרי", "זה", "בחנק"]
def paragraph11 : List String := ["וזוממי", "בת", "כהן", "ובועלה", "שכל", "המוזמין", "מקדימין", "לאותה", "מיתה", "חוץ", "מזוממי", "בת", "כהן", "ובועלה:"]
def paragraph22 : List String := ["המתנבא", "בשם", "עבודת", "כוכבים", "כגון", "נביאי", "הבעל"]
def context89ap23 : List String := ["הכובש", "את", "נבואתו", "כגון", "יונה", "בן", "אמיתי", "והמוותר", "על", "דברי", "נביא", "כגון"]
def context89ap12 : List String := ["גמ׳", "תנו", "רבנן", "שלשה", "מיתתן", "בידי", "אדם", "ושלשה", "מיתתן", "בידי", "שמים", "המתנבא", "מה", "שלא", "שמע", "ומה", "שלא", "נאמר", "לו", "והמתנבא", "בשם", "עבודת", "כוכבים", "מיתתן", "בידי", "אדם", "הכובש", "את", "נבואתו", "והמוותר", "על", "דברי", "נביא", "ונביא", "שעבר", "על", "דברי", "עצמו", "מיתתן", "בידי", "שמים"]
def words : List String := paragraph10 ++ paragraph11 ++ paragraph22

def mirrors (priestDaughter : Bool) := !priestDaughter
def human (utteredIdolatry withheld : Bool) := utteredIdolatry && !withheld

def inPassage (p : Person) : Bool :=
  if p = «prophets-of-baal» then decide ((words.drop 36).take 2 = ["נביאי", "הבעל"]) else
  if p = «jonah» then decide ((context89ap23.drop 3).take 4 = ["כגון", "יונה", "בן", "אמיתי"]) else
  false

theorem modeOfDeath (priest entered prior : Bool) :
    ((words.drop 4).take 5 = ["כיון", "שנכנסה", "לרשות", "הבעל", "לנשואין"] ∧
     (words.drop 26).take 5 = ["חוץ", "מזוממי", "בת", "כהן", "ובועלה:"]) ∧
    (((if priest then 2 else 1 : Nat) = 1 ↔ mirrors priest = true) ∧ ((entered && (prior || !prior)) = entered)) := by
  refine ⟨by decide, ?_⟩
  cases priest <;> cases entered <;> cases prior <;> decide

theorem twoExamples (u w : Bool) :
    (inPassage «prophets-of-baal» = true ∧
     inPassage «jonah» = true ∧
     (context89ap12.drop 19).take 7 = ["והמתנבא", "בשם", "עבודת", "כוכבים", "מיתתן", "בידי", "אדם"] ∧
     (context89ap12.drop 26).take 3 = ["הכובש", "את", "נבואתו"] ∧
     (words.drop 31).take 7 = ["המתנבא", "בשם", "עבודת", "כוכבים", "כגון", "נביאי", "הבעל"]) ∧
    (u ≠ w → (human u w = true ↔ w = false)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases w <;> decide

end Talmud.TheWitnessExceptionAndPropheticSpeech
