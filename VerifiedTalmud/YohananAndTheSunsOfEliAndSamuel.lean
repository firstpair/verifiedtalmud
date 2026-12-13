import VerifiedTalmud.Catalog
import VerifiedTalmud.TheSuccessionFromAkivaToAshi
/-! 38b:13. Rabbi Ḥiyya bar Abba reports Rabbi Yoḥanan’s teaching. From “a righteous person departs” through “Samuel of Ramah,” twenty-seven successive words match the succession passage in Kiddushin. Both earlier name witnesses are also checked. Use integer time points with Samuel’s rise at s and Eli’s sunset at e. Strict precedence is equivalent to having two distinct points in the closed interval of overlap. Merely meeting at one point is insufficient. -/
namespace Talmud.YohananAndTheSunsOfEliAndSamuel
open Catalog

def words : List String := ["אמר", "ר'", "חייא", "בר", "אבא", "אמר", "ר'", "יוחנן", "אין", "צדיק", "נפטר", "מן", "העולם", "עד", "שנברא", "צדיק", "כמותו", "שנאמר", "(קהלת", "א,", "ה)", "וזרח", "השמש", "ובא", "השמש", "עד", "שלא", "כבתה", "שמשו", "של", "עלי", "זרחה", "שמשו", "של", "שמואל", "הרמתי", "(אמר)", "ר'", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "ראה", "הקדוש", "ברוך", "הוא", "שצדיקים", "מועטין", "עמד", "ושתלן", "בכל", "דור", "ודור", "שנא'", "(שמואל", "א", "ב,", "ח)", "כי", "לה'", "מצוקי", "ארץ", "וישת", "עליהם", "תבל"]

def overlaps (s e t : Nat) := s ≤ t ∧ t ≤ e

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוחנן"]) else
  if p = «eli» then decide ((words.drop 30).take 1 = ["עלי"]) else
  if p = «samuel-(prophet)» then decide ((words.drop 34).take 2 = ["שמואל", "הרמתי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «eli» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 9).take 8 = ["צדיק", "נפטר", "מן", "העולם", "עד", "שנברא", "צדיק", "כמותו"] ∧
     (words.drop 25).take 11 = ["עד", "שלא", "כבתה", "שמשו", "של", "עלי", "זרחה", "שמשו", "של", "שמואל", "הרמתי"]) ∧
    ((words.drop 9).take 27 = (TheSuccessionFromAkivaToAshi.words.drop 24).take 27 ∧ TheSuccessionFromAkivaToAshi.inPassage «eli» = true ∧ TheSuccessionFromAkivaToAshi.inPassage «samuel-(prophet)» = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s e : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «eli» = true ∧
     inPassage «samuel-(prophet)» = true ∧
     (words.drop 25).take 6 = ["עד", "שלא", "כבתה", "שמשו", "של", "עלי"] ∧
     (words.drop 31).take 5 = ["זרחה", "שמשו", "של", "שמואל", "הרמתי"]) ∧
    (s < e ↔ ∃ a b, overlaps s e a ∧ overlaps s e b ∧ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  unfold overlaps
  constructor
  · intro h; exact ⟨s,e,by omega,by omega,by omega⟩
  · rintro ⟨a,b,h,k,g⟩; omega

end Talmud.YohananAndTheSunsOfEliAndSamuel
