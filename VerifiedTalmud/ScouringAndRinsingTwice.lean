import VerifiedTalmud.Catalog
/-! 97a:10–11. The first flag marks the Rabbis’ reading, the second that the verse uses two different verbs; on their reading scouring is with hot water and rinsing with cold. The first flag marks scouring as for a cup inside, the second rinsing as for a cup outside; both are required as two distinct acts, even in cold water. -/
namespace Talmud.ScouringAndRinsingTwice
open Catalog

def paragraph10 : List String := ["ורבנן", "א\"כ", "לכתוב", "קרא", "או", "מורק", "מורק", "או", "שוטף", "שוטף", "מאי", "ומורק", "ושוטף", "ש\"מ", "מריקה", "בחמין", "ושטיפה", "בצונן"]
def paragraph11 : List String := ["ורבי", "אי", "כתיב", "ומורק", "מורק", "ה\"א", "תרי", "זימני", "מורק", "או", "תרי", "זימני", "שוטף", "לכך", "כתיב", "ומורק", "ושוטף", "לומר", "לך", "מריקה", "כמריקת", "הכוס", "שטיפה", "כשטיפת", "הכוס:"]

def words : List String := paragraph10 ++ paragraph11
abbrev hotWaterForScouring (followsRabbis twoVerbs : Bool) := followsRabbis && twoVerbs
abbrev twoDistinctActs (scour rinse : Bool) := scour && rinse

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 18).take 3 = ["ורבי", "אי", "כתיב"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 14).take 4 = ["מריקה", "בחמין", "ושטיפה", "בצונן"]) ∧
    (hotWaterForScouring true v = v) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 35).take 5 = ["לומר", "לך", "מריקה", "כמריקת", "הכוס"]) ∧
    (twoDistinctActs true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ScouringAndRinsingTwice
