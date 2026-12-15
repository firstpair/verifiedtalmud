import VerifiedTalmud.Catalog
/-! 47a:8–9. The numbers count Gehazi and his sons. Rabbi Yoḥanan: the four lepers were Gehazi and his three sons, on whom Naaman’s leprosy cleaved as Elisha said. The flags mark sinning and causing the many to sin. Gehazi cited Elisha’s own teaching: one who sinned and caused the many to sin is not given the opportunity to repent. -/
namespace Talmud.ElishaAndGehaziWhoCausedTheManyToSin
open Catalog

def paragraph8 : List String := ["ומי", "שקיל", "כולי", "האי", "כסף", "ובגדים", "הוא", "דשקיל", "אמר", "ר'", "יצחק", "באותה", "שעה", "היה", "אלישע", "עוסק", "בשמנה", "שרצים", "אמר", "לו", "רשע", "הגיע", "עת", "ליטול", "שכר", "שמנה", "שרצים", "וצרעת", "נעמן", "תדבק", "בך", "ובזרעך", "לעולם", "(מלכים", "ב", "ז,", "ג)", "וארבעה", "אנשים", "היו", "מצורעים", "אמר", "רבי", "יוחנן", "זה", "גחזי", "ושלשת", "בניו"]
def paragraph9 : List String := ["(מלכים", "ב", "ח,", "ז)", "וילך", "אלישע", "דמשק", "למה", "הלך", "אמר", "ר'", "יוחנן", "שהלך", "להחזירו", "לגחזי", "בתשובה", "ולא", "חזר", "אמר", "לו", "חזור", "בך", "אמר", "לו", "כך", "מקובלני", "ממך", "כל", "מי", "שחטא", "והחטיא", "את", "הרבים", "אין", "מספיקין", "בידו", "לעשות", "תשובה"]

def words : List String := paragraph8 ++ paragraph9
abbrev lepers (gehazi sons : Nat) : Nat := gehazi + sons
abbrev givenToRepent (sinned causedManyToSin : Bool) := !(sinned && causedManyToSin)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yitzhak» then decide ((words.drop 9).take 2 = ["ר'", "יצחק"]) else
  if p = «elisha» then decide ((words.drop 14).take 1 = ["אלישע"]) else
  if p = «naaman» then decide ((words.drop 28).take 1 = ["נעמן"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 42).take 2 = ["רבי", "יוחנן"]) else
  if p = «gechazi» then decide ((words.drop 62).take 1 = ["לגחזי"]) else
  false

theorem textualCase (g s : Nat) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «elisha» = true ∧
     inPassage «naaman» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «gechazi» = true ∧
     (words.drop 41).take 7 = ["אמר", "רבי", "יוחנן", "זה", "גחזי", "ושלשת", "בניו"]) ∧
    (g = 1 → s = 3 → lepers g s = 4) := by
  refine ⟨by decide, ?_⟩
  unfold lepers
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yitzhak» = true ∧
     inPassage «elisha» = true ∧
     inPassage «naaman» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «gechazi» = true ∧
     (words.drop 75).take 11 = ["כל", "מי", "שחטא", "והחטיא", "את", "הרבים", "אין", "מספיקין", "בידו", "לעשות", "תשובה"]) ∧
    (givenToRepent true true = false ∧ givenToRepent s false = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ElishaAndGehaziWhoCausedTheManyToSin
