import VerifiedTalmud.Catalog
/-! 67a:9–10. The first flag marks that the parents converted, the second that the father is the lesser of the two. Among the nations one follows the male; after conversion one follows the lesser parent, which is the father only when he is the lesser. When Ravin came from Eretz Yisrael he reported it in the name of Rabbi Yoḥanan. Among the nations (not converted) the child follows the father whatever his standing. -/
namespace Talmud.LineageOfGentilesAndConverts
open Catalog

def paragraph9 : List String := ["והאיכא", "דכי", "אתא", "רבין", "אמר", "רבי", "יוחנן", "באומות", "הלך", "אחר", "הזכר"]
def paragraph10 : List String := ["נתגיירו", "הלך", "אחר", "הפגום", "שבשניהם", "תנא", "איזו", "זו", "למעוטי"]

def words : List String := paragraph9 ++ paragraph10
abbrev followsFather (converted fatherIsLesser : Bool) : Bool := !converted || fatherIsLesser
abbrev reportedBy (p : Person) : Option Person := if p = «ravin» then some «rabbi-yochanan-b-napacha» else none

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 1).take 3 = ["דכי", "אתא", "רבין"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["אמר", "רבי", "יוחנן"]) else
  false

theorem textualCase (c l : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 5 = ["נתגיירו", "הלך", "אחר", "הפגום", "שבשניהם"]) ∧
    (followsFather c l = true ↔ (c = false ∨ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases l <;> decide

theorem consequence  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 7).take 4 = ["באומות", "הלך", "אחר", "הזכר"]) ∧
    (reportedBy «ravin» = some «rabbi-yochanan-b-napacha» ∧ followsFather false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LineageOfGentilesAndConverts
