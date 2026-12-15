import VerifiedTalmud.Catalog
/-! 96b:18. If he cooked in it from the start of the Festival, he may cook in it the whole Festival. The flags mark Rabbi Tarfon’s view and a time past that for eating the offering. Scouring and rinsing are due by the end of the time for eating the offering; until then he may go on using it. -/
namespace Talmud.CookingThroughTheFestival
open Catalog

def words : List String := ["מתני׳", "רבי", "טרפון", "אומר", "בישל", "מתחילת", "הרגל", "יבשל", "בו", "כל", "הרגל", "וחכ\"א", "עד", "זמן", "אכילה", "מריקה", "ושטיפה", "מריקה", "כמריקת", "הכוס", "ושטיפה", "כשטיפת", "הכוס", "מריקה", "ושטיפה", "בצונן"]

abbrev mayCookOn (tarfonView pastEatingTime : Bool) : Bool := tarfonView || !pastEatingTime

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tarfon» then decide ((words.drop 1).take 2 = ["רבי", "טרפון"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 4).take 7 = ["בישל", "מתחילת", "הרגל", "יבשל", "בו", "כל", "הרגל"]) ∧
    (mayCookOn true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-tarfon» = true ∧
     (words.drop 11).take 4 = ["וחכ\"א", "עד", "זמן", "אכילה"]) ∧
    (mayCookOn false true = false ∧ mayCookOn false false = true ∧ mayCookOn t false = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.CookingThroughTheFestival
