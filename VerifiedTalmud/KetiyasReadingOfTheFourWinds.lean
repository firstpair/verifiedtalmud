import VerifiedTalmud.Catalog
/-! 10b:13. The verse compares with the four winds. Ketiya contrasts the directional wording that he would have expected for dispersal to the winds. The repeated phrase without names the winds first and Israel second. This is a textual comparison of Ketiya’s analogy. -/
namespace Talmud.KetiyasReadingOfTheFourWinds
open Catalog

def words : List String := ["אמר", "להו", "קטיעה", "בר", "שלום", "חדא", "דלא", "יכלת", "להו", "לכולהו", "דכתיב", "(זכריה", "ב,", "י)", "כי", "כארבע", "רוחות", "השמים", "פרשתי", "אתכם", "מאי", "קאמר", "אלימא", "דבדרתהון", "בד'", "רוחות", "האי", "כארבע", "רוחות", "לארבע", "רוחות", "מבעי", "ליה", "אלא", "כשם", "שא\"א", "לעולם", "בלא", "רוחות", "כך", "א\"א", "לעולם", "בלא", "ישראל", "ועוד", "קרו", "לך", "מלכותא", "קטיעה"]

abbrev wording := words.filter (fun s => s == "כארבע" || s == "לארבע")

def inPassage (p : Person) : Bool :=
  if p = «ketiya-b-shalom» then decide ((words.drop 2).take 3 = ["קטיעה", "בר", "שלום"]) else
  false

theorem textualCase  :
    (inPassage «ketiya-b-shalom» = true ∧
     (words.drop 14).take 6 = ["כי", "כארבע", "רוחות", "השמים", "פרשתי", "אתכם"] ∧
     (words.drop 29).take 4 = ["לארבע", "רוחות", "מבעי", "ליה"]) ∧
    (wording.head? = some "כארבע" ∧ wording.getLast? = some "לארבע") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ketiya-b-shalom» = true ∧
     (words.drop 33).take 11 = ["אלא", "כשם", "שא\"א", "לעולם", "בלא", "רוחות", "כך", "א\"א", "לעולם", "בלא", "ישראל"]) ∧
    (words.count "בלא" = 2 ∧ words.contains "ישראל" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KetiyasReadingOfTheFourWinds
