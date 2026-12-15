import VerifiedTalmud.Catalog
/-! 48b:9–10. On Ulla’s reading it is the injured party’s courtyard; for Shmuel the mishna states the typical case. The first flag is Ulla’s reading; the second the typical case. Ulla’s and Shmuel’s explanations of the mishna. -/
namespace Talmud.FatherOrSonInThePit
open Catalog

def paragraph9 : List String := ["בשלמא", "לעולא", "היינו", "דקתני", "היה", "אביו", "או", "בנו", "לתוכו", "אלא", "לשמואל", "מאי", "איריא", "אביו", "או", "בנו", "אפילו", "אחר", "נמי"]
def paragraph10 : List String := ["אורחיה", "דמילתא", "קתני:"]

def words : List String := paragraph9 ++ paragraph10
abbrev mentionsRelative (ullasReading typical : Bool) : Bool := ullasReading || typical
abbrev views : List Person := [«ulla», «shmuel-(amora)»]

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 1).take 1 = ["לעולא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 10).take 1 = ["לשמואל"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «ulla» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 4).take 5 = ["היה", "אביו", "או", "בנו", "לתוכו"]) ∧
    (mentionsRelative true t = true ∧ mentionsRelative false true = true ∧ mentionsRelative false false = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 9).take 4 = ["אלא", "לשמואל", "מאי", "איריא"]) ∧
    (views = [«ulla», «shmuel-(amora)»] ∧ views.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FatherOrSonInThePit
