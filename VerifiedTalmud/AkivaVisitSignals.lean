import VerifiedTalmud.Catalog
/-! 59b:6–7. Count the two occurrences with their intervening verb. Compare the final occurrence with the distance, Rabbi Eliezer’s question to Akiva and the disclosure in Akiva’s answer. -/
namespace Talmud.AkivaVisitSignals
open Catalog

def paragraph6 : List String := ["אמרו", "אותו", "היום", "הביאו", "כל", "טהרות", "שטיהר", "ר\"א", "ושרפום", "באש", "ונמנו", "עליו", "וברכוהו", "ואמרו", "מי", "ילך", "ויודיעו", "אמר", "להם", "ר\"ע", "אני", "אלך", "שמא", "ילך", "אדם", "שאינו", "הגון", "ויודיעו", "ונמצא", "מחריב", "את", "כל", "העולם", "כולו"]
def paragraph7 : List String := ["מה", "עשה", "ר\"ע", "לבש", "שחורים", "ונתעטף", "שחורים", "וישב", "לפניו", "ברחוק", "ארבע", "אמות", "אמר", "לו", "ר\"א", "עקיבא", "מה", "יום", "מיומים", "אמר", "לו", "רבי", "כמדומה", "לי", "שחבירים", "בדילים", "ממך", "אף", "הוא", "קרע", "בגדיו", "וחלץ", "מנעליו", "ונשמט", "וישב", "על", "גבי", "קרקע"]

def words : List String := paragraph6 ++ paragraph7
def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 38).take 1).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 7).take 1 = ["ר\"א"]) else
  if p = «rabbi-akiva» then decide ((words.drop 19).take 1 = ["ר\"ע"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 37).take 4 = ["לבש", "שחורים", "ונתעטף", "שחורים"]) ∧
    (hits = [38, 40]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 43).take 3 = ["ברחוק", "ארבע", "אמות"] ∧
     (words.drop 49).take 4 = ["עקיבא", "מה", "יום", "מיומים"] ∧
     (words.drop 58).take 3 = ["שחבירים", "בדילים", "ממך"]) ∧
    (hits.reverse.headD 0 < 44 ∧ 44 < 49 ∧ 49 < 58) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AkivaVisitSignals
