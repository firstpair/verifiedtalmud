import VerifiedTalmud.Catalog
/-! 26a:10. The first flag marks that the king initiated a killing, the second that the victims brought it on themselves. Shapur claimed a blessing because he never killed a Jew, so he initiated none. The flags are as before. There the Jews brought it upon themselves, so the king bears no blame whether or not he acted; Rabbi Ami describes the noise of the lyres that split the wall of Laodicea. -/
namespace Talmud.ShapurNeverKilledAJew
open Catalog

def words : List String := ["ומי", "קטל", "שבור", "מלכא", "יהודאי", "והא", "א\"ל", "שבור", "מלכא", "לשמואל", "תיתי", "לי", "דלא", "קטלי", "יהודי", "מעולם", "התם", "אינהו", "גרמי", "לנפשייהו", "דא\"ר", "אמי", "לקל", "יתירי", "דמזיגת", "קסרי", "פקע", "שורא", "דלודקיא"]

abbrev blameShapur (initiated selfCaused : Bool) : Bool := initiated && !selfCaused

def inPassage (p : Person) : Bool :=
  if p = «king-shapur» then decide ((words.drop 2).take 2 = ["שבור", "מלכא"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 9).take 1 = ["לשמואל"]) else
  if p = «rabbi-ammi» then decide ((words.drop 21).take 1 = ["אמי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «king-shapur» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 10).take 6 = ["תיתי", "לי", "דלא", "קטלי", "יהודי", "מעולם"]) ∧
    (blameShapur false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (i : Bool) :
    (inPassage «king-shapur» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-ammi» = true ∧
     (words.drop 16).take 4 = ["התם", "אינהו", "גרמי", "לנפשייהו"]) ∧
    (blameShapur i true = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ShapurNeverKilledAJew
