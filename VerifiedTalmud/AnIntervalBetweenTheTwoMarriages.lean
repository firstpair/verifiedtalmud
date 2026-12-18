import VerifiedTalmud.Catalog
/-! 8a:1–5. Use ordered times for the deceased brother’s marriage, his death and the survivor’s marriage. A strict gap after death represents prior eligibility. Ulla’s night case illustrates the missing opportunity. With the first marriage before death, the suggested need arises only if the survivor married after death. -/
namespace Talmud.AnIntervalBetweenTheTwoMarriages
open Catalog

def paragraph1 : List String := ["תינח", "היכא", "דנשא", "מת", "ואחר", "כך", "נשא", "חי", "דמגו", "דאישתרי", "איסור", "אשת", "אח", "אישתרי", "נמי", "איסור", "אחות", "אשה"]
def paragraph2 : List String := ["אלא", "נשא", "חי", "ואח\"כ", "נשא", "מת", "איסור", "אחות", "אשה", "קדים"]
def paragraph3 : List String := ["ואפי'", "נשא", "מת", "נמי", "תינח", "היכא", "דנשא", "מת", "ומת", "ואח\"כ", "נשא", "חי", "דחזיא", "ליה", "דביני", "ביני", "אלא", "נשא", "מת", "ולא", "מת", "ואחר", "כך", "נשא", "חי", "לא", "איחזיא", "ליה", "כלל"]
def paragraph4 : List String := ["מי", "לא", "מודי", "עולא", "שאם", "ראה", "קרי", "בליל", "שמיני", "שאין", "מכניס", "ידיו", "לבהונות", "שלא", "יצא", "בשעה", "שהיא", "ראויה", "להביא", "בה", "קרבן"]
def paragraph5 : List String := ["אלא", "כי", "איצטריך", "עליה", "היכא", "דנשא", "מת", "ומת", "ואח\"כ", "נשא", "חי"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4 ++ paragraph5
abbrev opening1922 (first death second : Nat) := first < death ∧ death < second

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 60).take 1 = ["עולא"]) else
  false

theorem textualCase (a d b : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 24).take 4 = ["איסור", "אחות", "אשה", "קדים"] ∧
     (words.drop 40).take 4 = ["דחזיא", "ליה", "דביני", "ביני"]) ∧
    (a < d → a < b → (¬ opening1922 a d b ↔ b ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold opening1922
  omega

theorem consequence (a d b : Nat) :
    (inPassage «ulla» = true ∧
     (words.drop 70).take 8 = ["שלא", "יצא", "בשעה", "שהיא", "ראויה", "להביא", "בה", "קרבן"] ∧
     (words.drop 78).take 11 = ["אלא", "כי", "איצטריך", "עליה", "היכא", "דנשא", "מת", "ומת", "ואח\"כ", "נשא", "חי"]) ∧
    (a < d → (opening1922 a d b ↔ a < b ∧ d < b)) := by
  refine ⟨by decide, ?_⟩
  unfold opening1922
  omega

end Talmud.AnIntervalBetweenTheTwoMarriages
