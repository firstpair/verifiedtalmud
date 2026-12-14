import VerifiedTalmud.Catalog
/-! 40b:11–13. The first clause assumes that a change of custody does not change the ox’s status and the last that it does, so he assigns them to different tannaim. The record stores whether each holds that a change of custody changes the status of the ox. -/
namespace Talmud.CustodyAndTheForewarnedOx
open Catalog

def paragraph11 : List String := ["א\"ר", "יוחנן", "תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]
def paragraph12 : List String := ["רבה", "אמר", "מדרישא", "רשות", "אינה", "משנה", "סיפא", "נמי", "רשות", "אינה", "משנה", "וסיפא", "היינו", "טעמא", "משום", "דא\"ל", "לאו", "כל", "כמינך", "דמייעדת", "ליה", "לתוראי"]
def paragraph13 : List String := ["רב", "פפא", "אמר", "מדסיפא", "רשות", "משנה", "רישא", "נמי", "רשות", "משנה", "ורישא", "היינו", "טעמא", "משום", "דכל", "מקום", "שהולך", "שם", "בעליו", "עליו:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev custodyChanges (p : Person) : Option Bool := if p = «rabbah-b-nachmani» then some false else if p = «rav-pappa» then some true else none
abbrev oneTanna (firstChanges lastChanges : Bool) := firstChanges == lastChanges

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["יוחנן", "תברא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 9).take 3 = ["רבה", "אמר", "מדרישא"]) else
  if p = «rav-pappa» then decide ((words.drop 31).take 4 = ["רב", "פפא", "אמר", "מדסיפא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 2).take 7 = ["תברא", "מי", "ששנה", "זו", "לא", "שנה", "זו"]) ∧
    (oneTanna false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 11).take 9 = ["מדרישא", "רשות", "אינה", "משנה", "סיפא", "נמי", "רשות", "אינה", "משנה"] ∧
     (words.drop 34).take 7 = ["מדסיפא", "רשות", "משנה", "רישא", "נמי", "רשות", "משנה"]) ∧
    (custodyChanges «rabbah-b-nachmani» = some false ∧ custodyChanges «rav-pappa» = some true ∧ oneTanna false false = true ∧ oneTanna true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CustodyAndTheForewarnedOx
