import VerifiedTalmud.Catalog
/-! 142a:6–7. Thoughts are 0 idolatry, 1 another sin. Rav Aḥa bar Yaakov reads “take Israel in their heart” as idolatrous thought, which God counts as a deed; other evil thoughts He does not. The first flag marks one on the way to a mitzva, the second idolatrous thought. Rabbi Elazar says those on a mitzva errand are not harmed, unless such thought is present. -/
namespace Talmud.MessengersOfAMitzvaUnharmed
open Catalog

def paragraph6 : List String := ["ודלמא", "מהרהר", "בעבודה", "זרה", "הוה", "דכתיב", "(יחזקאל", "יד,", "ה)", "למען", "תפוש", "את", "בית", "ישראל", "בלבם", "ואמר", "רב", "אחא", "בר", "יעקב", "זו", "מחשבת", "עבודה", "זרה"]
def paragraph7 : List String := ["הכי", "קאמר", "אם", "איתא", "דאיכא", "שכר", "מצות", "בהאי", "עלמא", "תהני", "ליה", "ותגן", "עליה", "דלא", "ליתי", "לידי", "הרהור", "וליתזק", "אלא", "שכר", "מצות", "בהאי", "עלמא", "ליכא", "והאמר", "ר'", "אלעזר", "שלוחי", "מצוה", "אינן", "נזוקים", "בחזרתם", "שאני"]

def words : List String := paragraph6 ++ paragraph7
abbrev countedAsDeed (thought : Nat) : Bool := thought == 0
abbrev harmed (onMitzva idolatrousThought : Bool) : Bool := !onMitzva || idolatrousThought

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-yaakov» then decide ((words.drop 15).take 5 = ["ואמר", "רב", "אחא", "בר", "יעקב"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 48).take 3 = ["והאמר", "ר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 4 = ["זו", "מחשבת", "עבודה", "זרה"]) ∧
    (countedAsDeed 0 = true ∧ countedAsDeed 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rav-aha-b-yaakov» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 51).take 4 = ["שלוחי", "מצוה", "אינן", "נזוקים"]) ∧
    (harmed true false = false ∧ harmed false t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.MessengersOfAMitzvaUnharmed
