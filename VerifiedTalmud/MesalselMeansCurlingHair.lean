import VerifiedTalmud.Catalog
/-! 3a:3–4. The flags mark a usage of the word about hair and a context of Torah study. The maidservant of Rabbi’s house said “how long will you curl your hair”, a usage about hair. The flags mark saying “I am hereby a curler” and holding his hair while saying it. Shmuel: the case is one where he holds his hair, so he becomes a nazirite. -/
namespace Talmud.MesalselMeansCurlingHair
open Catalog

def paragraph3 : List String := ["הריני", "מסלסל:", "ממאי", "דהדין", "סלסול", "שערא", "כדאמרה", "ליה", "ההיא", "אמתא", "דבי", "רבי", "לההוא", "גברא", "עד", "מתי", "אתה", "מסלסל", "בשערך"]
def paragraph4 : List String := ["אימא", "תורה", "דכתיב", "(משלי", "ד,", "ח)", "סלסלה", "ותרוממך", "אמר", "שמואל", "הכא", "נמי", "שתפוס", "בשערו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev hairSense (usedForHair torahContext : Bool) := usedForHair && !torahContext
abbrev isNazirite (saysMesalsel holdsHair : Bool) := saysMesalsel && holdsHair

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 11).take 1 = ["רבי"]) else
  if p = «shmuel-(amora)» then decide ((words.drop 28).take 1 = ["שמואל"]) else
  false

theorem textualCase (u t : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 14).take 5 = ["עד", "מתי", "אתה", "מסלסל", "בשערך"]) ∧
    (hairSense true false = true ∧ hairSense u true = false ∧ hairSense false t = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases t <;> decide

theorem consequence (s h : Bool) :
    (inPassage «rabi» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 27).take 5 = ["אמר", "שמואל", "הכא", "נמי", "שתפוס"]) ∧
    (isNazirite true true = true ∧ isNazirite s false = false ∧ isNazirite false h = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

end Talmud.MesalselMeansCurlingHair
