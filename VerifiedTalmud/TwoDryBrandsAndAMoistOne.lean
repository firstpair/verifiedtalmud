import VerifiedTalmud.Catalog
/-! 93a:15–17. The two prophets choose Joshua the High Priest, matching the three of Ḥananiah, Mishael and Azariah. Nebuchadnezzar, the speaker, is not named in the Hebrew of these lines. The flags mark wicked men with him and license given to the fire. Abraham had no wicked company, so the fire had no license. -/
namespace Talmud.TwoDryBrandsAndAMoistOne
open Catalog

def paragraph15 : List String := ["אמרו", "ליה", "אינון", "תלתא", "הוו", "ואנן", "תרין", "אמר", "להו", "בחרו", "לכון", "מאן", "דבעיתו", "בהדייכו", "אמרו", "יהושע", "כהן", "גדול", "סברי", "ליתי", "יהושע", "דנפיש", "זכותיה", "ומגנא", "עלן"]
def paragraph16 : List String := ["אחתיוהו", "שדינהו", "אינהו", "איקלו", "יהושע", "כהן", "גדול", "איחרוכי", "מאניה", "שנאמר", "(זכריה", "ג,", "א)", "ויראני", "את", "יהושע", "הכהן", "הגדול", "עומד", "לפני", "מלאך", "ה'", "וגו'", "וכתיב", "(זכריה", "ג,", "ב)", "ויאמר", "ה'", "אל", "השטן", "יגער", "ה'", "בך", "וגו'"]
def paragraph17 : List String := ["א\"ל", "ידענא", "דצדיקא", "את", "אלא", "מאי", "טעמא", "אהניא", "בך", "פורתא", "נורא", "חנניה", "מישאל", "ועזריה", "לא", "אהניא", "בהו", "כלל", "א\"ל", "אינהו", "תלתא", "הוו", "ואנא", "חד", "א\"ל", "והא", "אברהם", "יחיד", "הוה", "התם", "לא", "הוו", "רשעים", "בהדיה", "ולא", "אתיהיב", "רשותא", "לנורא", "הכא", "הוו", "רשעים", "בהדי", "ואתיהיב", "רשותא", "לנורא", "היינו", "דאמרי", "אינשי", "תרי", "אודי", "יבישי", "וחד", "רטיבא", "אוקדן", "יבישי", "לרטיבא"]

def words : List String := paragraph15 ++ paragraph16 ++ paragraph17
abbrev threeInFire (falseProphets chosen : Nat) : Nat := falseProphets + chosen
abbrev singed (wickedWithHim fireLicensed : Bool) : Bool := wickedWithHim && fireLicensed

def inPassage (p : Person) : Bool :=
  if p = «joshua-the-high-priest» then decide ((words.drop 14).take 4 = ["אמרו", "יהושע", "כהן", "גדול"]) else
  if p = «chananiah-mishael-and-azariah» then decide ((words.drop 71).take 4 = ["חנניה", "מישאל", "ועזריה", "לא"]) else
  if p = «abraham» then decide ((words.drop 85).take 3 = ["והא", "אברהם", "יחיד"]) else
  false

theorem textualCase (p c : Nat) :
    (inPassage «joshua-the-high-priest» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 2).take 5 = ["אינון", "תלתא", "הוו", "ואנן", "תרין"]) ∧
    (p = 2 → c = 1 → threeInFire p c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold threeInFire
  omega

theorem consequence (w l : Bool) :
    (inPassage «joshua-the-high-priest» = true ∧
     inPassage «chananiah-mishael-and-azariah» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 89).take 9 = ["התם", "לא", "הוו", "רשעים", "בהדיה", "ולא", "אתיהיב", "רשותא", "לנורא"]) ∧
    (singed false l = false ∧ (singed w l = true ↔ w = true ∧ l = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases l <;> decide

end Talmud.TwoDryBrandsAndAMoistOne
