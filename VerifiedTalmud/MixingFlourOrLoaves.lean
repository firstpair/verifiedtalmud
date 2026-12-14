import VerifiedTalmud.Catalog
/-! 75a:2–3. He mixes it once formed into loaves, citing “loaves mixed”. Loaves of the thanks offering cannot be mixed once they are loaves, so the flour is mixed. -/
namespace Talmud.MixingFlourOrLoaves
open Catalog

def paragraph2 : List String := ["חלות", "בוללן", "דברי", "רבי", "וחכמים", "אומרים", "סולת:"]
def paragraph3 : List String := ["תנו", "רבנן", "(ויקרא", "ב,", "ה)", "סלת", "בלולה", "מלמד", "שנבללת", "סולת", "רבי", "אומר", "חלות", "בוללן", "שנאמר", "(ויקרא", "ז,", "יב)", "חלות", "בלולות", "אמרו", "לו", "והלא", "לחמי", "תודה", "נאמר", "בהן", "חלות", "ואי", "אפשר", "לבוללן", "כשהן", "חלות", "אלא", "סולת"]

def words : List String := paragraph2 ++ paragraph3
abbrev mixesAsLoaves (rabbiView asLoaves : Bool) := if rabbiView then asLoaves else !asLoaves

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 17).take 2 = ["רבי", "אומר"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 4 = ["רבי", "אומר", "חלות", "בוללן"]) ∧
    (mixesAsLoaves true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 35).take 7 = ["ואי", "אפשר", "לבוללן", "כשהן", "חלות", "אלא", "סולת"]) ∧
    (mixesAsLoaves false l = !l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.MixingFlourOrLoaves
