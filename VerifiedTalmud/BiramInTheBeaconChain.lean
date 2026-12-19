import VerifiedTalmud.Catalog
/-! 23a:14. The question and answer cross the page break. Apply the identification from 23b:1 to the five named beacon stations in the order listed on 22b. Replacing the terminal name leaves the station count and the first four names intact. -/
namespace Talmud.BiramInTheBeaconChain
open Catalog

def words : List String := ["ומאין", "היו", "משיאין", "משואות", "כו'", "ומבית", "בלתין:", "מאי", "בית", "בלתין", "אמר", "רב"]

def context22bp13 : List String := ["ומאין", "היו", "משיאין", "משואות", "מהר", "המשחה", "לסרטבא", "ומסרטבא", "לגרופינא", "ומגרופינא", "לחוורן", "ומחוורן", "לבית", "בלתין", "ומבית", "בלתין", "לא", "זזו", "משם", "אלא", "מוליך", "ומביא", "ומעלה", "ומוריד", "עד", "שהיה", "רואה", "כל", "הגולה", "לפניו", "כמדורת", "האש:"]
def context23bp1 : List String := ["זו", "בירם"]
def stations := ["הר המשחה", "סרטבא", "גרופינא", "חוורן", "בית בלתין"]
def identify (s : String) := if s = "בית בלתין" then "בירם" else s

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 10).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 4 = ["ומאין", "היו", "משיאין", "משואות"] ∧
     (words.drop 5).take 2 = ["ומבית", "בלתין:"]) ∧
    (((context22bp13.drop 4).take 10 = ["מהר", "המשחה", "לסרטבא", "ומסרטבא", "לגרופינא", "ומגרופינא", "לחוורן", "ומחוורן", "לבית", "בלתין"] ∧ (context23bp1.drop 0).take 2 = ["זו", "בירם"]) ∧ ((stations.map identify).getLast? = some "בירם")) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 7).take 5 = ["מאי", "בית", "בלתין", "אמר", "רב"]) ∧
    (((context22bp13.drop 4).take 10 = ["מהר", "המשחה", "לסרטבא", "ומסרטבא", "לגרופינא", "ומגרופינא", "לחוורן", "ומחוורן", "לבית", "בלתין"] ∧ (context23bp1.drop 0).take 2 = ["זו", "בירם"]) ∧ ((stations.map identify).length = 5 ∧ (stations.map identify).take 4 = stations.take 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BiramInTheBeaconChain
