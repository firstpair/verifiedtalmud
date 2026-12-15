import VerifiedTalmud.Catalog
/-! 98a:4–5. The flags mark that the man is a convert and that the brother married her after converting. In Rabbi Yosei’s report the prohibition of a brother’s wife does not apply to a convert whose brother married her before converting. The flags mark that the brother married her as a gentile and that he converted later. The case is that the brother married her as a gentile; the novelty is that no decree is made because of a marriage after conversion. -/
namespace Talmud.NiftayimTheConvertAndHisBrothersWife
open Catalog

def paragraph4 : List String := ["ת\"ש", "דאמר", "רבי", "יוסי", "מעשה", "בניפטיים", "הגר", "שנשא", "אשת", "אחיו", "מאמו", "ובא", "מעשה", "לפני", "חכמים", "ואמרו", "אין", "אישות", "לגר", "ואלא", "גר", "דקדיש", "ה\"נ", "לא", "תפסי", "בה", "קדושין", "אלא", "אימא", "אין", "איסור", "אשת", "אח", "לגר", "מאי", "לאו", "דנסבא", "אח", "כשהוא", "גר"]
def paragraph5 : List String := ["לא", "דנסבא", "כשהוא", "עובד", "כוכבים", "כשהוא", "עובד", "כוכבים", "מאי", "למימרא", "מהו", "דתימא", "ליגזור", "כשהוא", "עובד", "כוכבים", "אטו", "כשהוא", "גר", "קמ\"ל"]

def words : List String := paragraph4 ++ paragraph5
abbrev brothersWifeBarred (p : Person) (convert marriedAsConvert : Bool) : Bool := decide (p = «rabbi-yose-b-chalafta») && (!convert || marriedAsConvert)
abbrev decreeNeeded (marriedAsGentile convertedLater : Bool) : Bool := marriedAsGentile && !convertedLater

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 2 = ["רבי", "יוסי"]) else
  false

theorem textualCase (c m : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 27).take 7 = ["אלא", "אימא", "אין", "איסור", "אשת", "אח", "לגר"]) ∧
    (brothersWifeBarred «rabbi-yose-b-chalafta» c m = true ↔ c = false ∨ m = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases m <;> decide

theorem consequence (g c : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 40).take 5 = ["לא", "דנסבא", "כשהוא", "עובד", "כוכבים"]) ∧
    (decreeNeeded g c = false ↔ g = false ∨ c = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases c <;> decide

end Talmud.NiftayimTheConvertAndHisBrothersWife
