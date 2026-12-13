import VerifiedTalmud.Catalog
/-! 9a:6. The first charge occurs twice with the second charge between those occurrences. This checks the order of exposition. The two mentions of the first charge both precede the verse about Eli and the qualification introduced by Rabbi Yoḥanan. The paragraph breaks off before its explanation ends. -/
namespace Talmud.TortaShilohTwoCharges
open Catalog

def words : List String := ["א\"ר", "יוחנן", "בן", "תורתא", "מפני", "מה", "חרבה", "שילה", "מפני", "שהיו", "בה", "שני", "דברים", "גלוי", "עריות", "ובזיון", "קדשים", "גלוי", "עריות", "דכתיב", "(שמואל", "א", "ב,", "כב)", "ועלי", "זקן", "מאד", "ושמע", "את", "כל", "אשר", "יעשון", "בניו", "לכל", "ישראל", "ואת", "אשר", "ישכבון", "את", "הנשים", "הצובאות", "פתח", "אהל", "מועד", "ואע\"ג", "דאמר", "ר'", "שמואל", "בר", "נחמני", "א\"ר", "יוחנן", "כל", "האומר", "בני", "עלי", "חטאו", "אינו", "אלא", "טועה", "מתוך"]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 13).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-torta» then decide ((words.drop 1).take 3 = ["יוחנן", "בן", "תורתא"]) else
  if p = «eli» then decide ((words.drop 24).take 1 = ["ועלי"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 47).take 3 = ["שמואל", "בר", "נחמני"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 51).take 3 = ["יוחנן", "כל", "האומר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yohanan-b-torta» = true ∧
     inPassage «eli» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 6 = ["שני", "דברים", "גלוי", "עריות", "ובזיון", "קדשים"] ∧
     (words.drop 17).take 3 = ["גלוי", "עריות", "דכתיב"]) ∧
    (hits.length = 2 ∧ hits.headD 0 < 15 ∧ 15 < hits.getLast?.getD 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yohanan-b-torta» = true ∧
     inPassage «eli» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 24).take 3 = ["ועלי", "זקן", "מאד"] ∧
     (words.drop 52).take 8 = ["כל", "האומר", "בני", "עלי", "חטאו", "אינו", "אלא", "טועה"]) ∧
    (hits.all (· < 24) = true ∧ 24 < (52 : Nat)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TortaShilohTwoCharges
