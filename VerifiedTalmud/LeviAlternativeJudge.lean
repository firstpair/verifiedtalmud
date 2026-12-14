import VerifiedTalmud.Catalog
/-! 54a:6. The report gives Levi and Mar Ukva as alternative judges. Count standalone occurrences of the Aramaic word, excluding the prefixed occurrence before Levi. The thirteen years precede the alternative attributions and the objection to the manner of possession follows both. -/
namespace Talmud.LeviAlternativeJudge
open Catalog

def words : List String := ["ההיא", "איתתא", "דאכלה", "דיקלא", "בתפשיחא", "תליסר", "שנין", "אתא", "ההוא", "רפיק", "תותיה", "פורתא", "אתא", "לקמיה", "דלוי", "ואמרי", "לה", "קמיה", "דמר", "עוקבא", "אוקמיה", "בידיה", "אתאי", "קא", "צווחא", "קמיה", "אמר", "לה", "מאי", "אעביד", "לך", "דלא", "אחזיקת", "כדמחזקי", "אינשי"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 17).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 14).take 1 = ["דלוי"]) else
  if p = «mar-ukva» then decide ((words.drop 19).take 1 = ["עוקבא"]) else
  false

theorem textualCase  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 13).take 7 = ["לקמיה", "דלוי", "ואמרי", "לה", "קמיה", "דמר", "עוקבא"]) ∧
    (hits = [17, 25]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «mar-ukva» = true ∧
     (words.drop 5).take 2 = ["תליסר", "שנין"] ∧
     (words.drop 31).take 4 = ["דלא", "אחזיקת", "כדמחזקי", "אינשי"]) ∧
    (5 < 14 ∧ 14 < 19 ∧ 19 < 31) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeviAlternativeJudge
