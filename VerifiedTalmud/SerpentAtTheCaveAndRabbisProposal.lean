import VerifiedTalmud.Catalog
/-! 84b:12–13. The flags mark that the serpent coiled round the cave opened its mouth and that the son’s bier entered. Burial beside the father needed both. The son and father, Rabbi Elazar son of Rabbi Shimon and Rabbi Shimon, are named only in the English. The flags mark that her husband accepted suffering upon himself and that she knew it. On that ground she says he was greater than Rabbi in deeds, whatever the case in Torah. Rabbi is Rabbi Yehuda HaNasi. -/
namespace Talmud.SerpentAtTheCaveAndRabbisProposal
open Catalog

def paragraph12 : List String := ["יומא", "חד", "מעלי", "יומא", "דכיפורי", "הוה", "הוו", "טרידי", "שדרו", "רבנן", "לבני", "בירי", "ואסקוהו", "לערסיה", "ואמטיוה", "למערתא", "דאבוה", "אשכחוה", "לעכנא", "דהדרא", "לה", "למערתא", "אמרו", "לה", "עכנא", "עכנא", "פתחי", "פיך", "ויכנס", "בן", "אצל", "אביו", "פתח", "להו"]
def paragraph13 : List String := ["שלח", "רבי", "לדבר", "באשתו", "שלחה", "ליה", "כלי", "שנשתמש", "בו", "קודש", "ישתמש", "בו", "חול", "תמן", "אמרין", "באתר", "דמרי", "ביתא", "תלא", "זייניה", "כולבא", "רעיא", "קולתיה", "תלא", "שלח", "לה", "נהי", "דבתורה", "גדול", "ממני", "אבל", "במעשים", "טובים", "מי", "גדול", "ממני", "שלחה", "ליה", "בתורה", "מיהא", "גדול", "ממך", "לא", "ידענא", "במעשים", "ידענא", "דהא", "קביל", "עליה", "יסורי"]

def words : List String := paragraph12 ++ paragraph13
abbrev buriedBesideFather (serpentOpened sonEnters : Bool) : Bool := serpentOpened && sonEnters
abbrev greaterInDeeds (acceptedSuffering knownToHer : Bool) : Bool := acceptedSuffering && knownToHer

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 34).take 2 = ["שלח", "רבי"]) else
  false

theorem textualCase (o e : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 24).take 8 = ["עכנא", "עכנא", "פתחי", "פיך", "ויכנס", "בן", "אצל", "אביו"]) ∧
    (buriedBesideFather o e = true ↔ o = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases e <;> decide

theorem consequence (a k : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 72).take 8 = ["בתורה", "מיהא", "גדול", "ממך", "לא", "ידענא", "במעשים", "ידענא"]) ∧
    (greaterInDeeds a k = true ↔ a = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

end Talmud.SerpentAtTheCaveAndRabbisProposal
