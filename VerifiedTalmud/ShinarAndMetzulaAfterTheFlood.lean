import VerifiedTalmud.Catalog
/-! 113b:4. The first flag marks the dead of the Flood, the second that they were deposited there. Reish Lakish says Babylonia is called Shinar because all who died in the Flood were deposited there; Rabbi Yoḥanan gives Metzula, where they sank. The first flag marks harmful soil, the second that the bodies have decomposed. Since the soil is harmful, the Sages decreed against eating it, even though the bodies have decomposed. -/
namespace Talmud.ShinarAndMetzulaAfterTheFlood
open Catalog

def words : List String := ["אמר", "ריש", "לקיש", "למה", "נקרא", "שמה", "שנער", "שכל", "מתי", "מבול", "ננערו", "לשם", "א\"ר", "יוחנן", "למה", "נקרא", "שמה", "מצולה", "שכל", "מתי", "מבול", "נצטללו", "לשם", "[וי\"א", "כאילו", "אוכל]", "שקצים", "ורמשים", "והא", "ודאי", "איתמחויי", "איתמחו", "אמרי", "כיון", "דמלקי", "גזרו", "ביה", "רבנן", "דהא", "ההוא", "גברא", "דאכל", "גרגישתא", "ואכל", "תחלי", "וקדחו", "ליה", "תחליה", "בלביה", "ומית"]

abbrev namedShinar (floodDead deposited : Bool) : Bool := floodDead && deposited
abbrev soilForbidden (harmful putrefied : Bool) : Bool := harmful || !putrefied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 1).take 2 = ["ריש", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 13).take 1 = ["יוחנן"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 9 = ["למה", "נקרא", "שמה", "שנער", "שכל", "מתי", "מבול", "ננערו", "לשם"]) ∧
    (namedShinar true d = d ∧ namedShinar false d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 5 = ["כיון", "דמלקי", "גזרו", "ביה", "רבנן"]) ∧
    (soilForbidden true p = true ∧ soilForbidden false true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ShinarAndMetzulaAfterTheFlood
