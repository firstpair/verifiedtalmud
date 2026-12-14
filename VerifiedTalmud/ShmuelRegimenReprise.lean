import VerifiedTalmud.Catalog
/-! 110b:5. Count complete occurrences of Shmuel’s maxim in the paragraph. Compare the starts of the two repetitions with the position of the word Sira. -/
namespace Talmud.ShmuelRegimenReprise
open Catalog

def words : List String := ["רשב\"ג", "אומר", "כו':", "מאי", "בודק", "כדשמואל", "דאמר", "שמואל", "שינוי", "וסת", "תחלת", "חולי", "מעים", "כתוב", "בספר", "בן", "סירא", "(משלי", "טו,", "טו)", "כל", "ימי", "עני", "רעים", "והאיכא", "שבתות", "וימים", "טובים", "כדשמואל", "דאמר", "שמואל", "שינוי", "וסת", "תחלת", "חולי", "מעים"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 8).take 5).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 0).take 1 = ["רשב\"ג"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 7).take 1 = ["שמואל"]) else
  if p = «ben-sira» then decide ((words.drop 16).take 1 = ["סירא"]) else
  false

theorem textualCase  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ben-sira» = true ∧
     (words.drop 3).take 10 = ["מאי", "בודק", "כדשמואל", "דאמר", "שמואל", "שינוי", "וסת", "תחלת", "חולי", "מעים"]) ∧
    (hits.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «ben-sira» = true ∧
     (words.drop 24).take 7 = ["והאיכא", "שבתות", "וימים", "טובים", "כדשמואל", "דאמר", "שמואל"]) ∧
    (hits.headD 0 < 16 ∧ 16 < hits.reverse.headD 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShmuelRegimenReprise
