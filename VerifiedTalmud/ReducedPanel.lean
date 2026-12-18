import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 104a:9-10. Rabbi Yoḥanan the Cobbler and Rabbi Shimon accept a deficient panel. Rav Naḥman rejects following that pair.
MODEL: Model two judges, three with one disqualification and three qualified. Exclude the separate private incident and sole-judge debate.
-/
namespace Talmud.ReducedPanel
open Catalog

def test (v : Person) (size disqualified : Nat) := size-disqualified≥(if v=«rav-nachman-b-yaakov» then 3 else 2)

def attribution9 : List String := ["אלא", "יחידי", "קא", "קשיא", "ליה", "היכי", "עביד", "ביחידי", "דיחידאה", "קתני", "לה", "דתנן", "חלצה", "בשנים", "או", "בשלשה", "ונמצא", "אחד", "מהן", "קרוב", "או", "פסול", "חליצתה", "פסולה", "ור\"ש", "ורבי", "יוחנן", "הסנדלר", "מכשירים", "ומעשה", "באחד", "שחלץ", "בינו", "לבינה", "בבית", "האסורים", "ובא", "מעשה", "לפני", "ר\"ע", "והכשיר"]
def attribution10 : List String := ["ואמר", "רב", "יוסף", "בר", "מניומי", "אמר", "רב", "נחמן", "אין", "הלכה", "כאותו", "הזוג", "ואב\"א", "כולהו", "נמי", "יחידאה", "קתני", "להו", "דתניא", "א\"ר", "ישמעאל", "בר'", "יוסי", "אני", "ראיתי", "את", "רבי", "ישמעאל", "בן", "אלישע", "שחלץ", "במוק", "ביחידי", "ובלילה:"]

def participant (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((attribution9.drop 38).take 2 = ["לפני", "ר\"ע"]) else
  if p = «rav-yosef-bar-minyumi» then decide ((attribution10.drop 1).take 4 = ["רב", "יוסף", "בר", "מניומי"]) else
  if p = «rabbi-yishmael-b-yose» then decide ((attribution10.drop 19).take 4 = ["א\"ר", "ישמעאל", "בר'", "יוסי"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((attribution10.drop 26).take 4 = ["רבי", "ישמעאל", "בן", "אלישע"]) else
  false

theorem coincidence (n d : Nat) :
    (participant «rabbi-akiva» = true ∧
     participant «rav-yosef-bar-minyumi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    ((test «rabbi-yohanan-hasandlar» n d ↔ test «shimon-bar-yochai» n d) ∧ ((test «rabbi-yohanan-hasandlar» n d ∧ ¬test «rav-nachman-b-yaakov» n d) ↔ n=d+2)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yohanan-hasandlar»,«shimon-bar-yochai»,«rav-nachman-b-yaakov»] at * <;> omega

theorem substitution (n d : Nat) :
    (participant «rabbi-akiva» = true ∧
     participant «rav-yosef-bar-minyumi» = true ∧
     participant «rabbi-yishmael-b-yose» = true ∧
     participant «rabbi-yishmael-b-elisha» = true) ∧
    ((test «rabbi-yohanan-hasandlar» (n+1) (d+1) ↔ test «rabbi-yohanan-hasandlar» n d) ∧ (test «rav-nachman-b-yaakov» (n+1) (d+1) ↔ test «rav-nachman-b-yaakov» n d)) := by
  refine ⟨by decide, ?_⟩
  simp [test,«rabbi-yohanan-hasandlar»,«rav-nachman-b-yaakov»] at * <;> omega

end Talmud.ReducedPanel
