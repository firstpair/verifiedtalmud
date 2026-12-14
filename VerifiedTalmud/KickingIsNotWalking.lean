import VerifiedTalmud.Catalog
/-! 32a:14–15. The first flag marks that the barrel’s owner stopped, the second that he called out; when he stopped without calling out, the beam’s owner is exempt. ר"ל is Reish Lakish. The first flag marks permission to pass over the other, the second a kick; even with permission to pass, a kick is not permitted, so the kicking cow’s owner is liable. -/
namespace Talmud.KickingIsNotWalking
open Catalog

def paragraph14 : List String := ["אלא", "סיפא", "דמתני'", "מסייע", "ליה", "לר\"ל", "דקתני", "היה", "בעל", "חבית", "ראשון", "ובעל", "קורה", "אחרון", "נשברה", "חבית", "בקורה", "חייב", "ואם", "עמד", "בעל", "חבית", "פטור", "והא", "הכא", "דכמהלכת", "ברבוצה", "דמי", "וקתני", "פטור"]
def paragraph15 : List String := ["מתני'", "דכי", "אורחיה", "קא", "מסגי", "הכא", "א\"ל", "נהי", "דאית", "לך", "רשות", "לסגויי", "עלי", "לבעוטי", "בי", "לית", "לך", "רשותא:"]

def words : List String := paragraph14 ++ paragraph15
abbrev beamOwnerLiable (barrelStopped spokeUp : Bool) := !barrelStopped || spokeUp
abbrev kickerLiable (permittedToPass kicked : Bool) := kicked || !permittedToPass

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 3).take 3 = ["מסייע", "ליה", "לר\"ל"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 18).take 5 = ["ואם", "עמד", "בעל", "חבית", "פטור"]) ∧
    (beamOwnerLiable true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 37).take 6 = ["נהי", "דאית", "לך", "רשות", "לסגויי", "עלי"]) ∧
    (kickerLiable true k = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.KickingIsNotWalking
