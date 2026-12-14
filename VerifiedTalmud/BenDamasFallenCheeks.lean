import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 56b:2–3. The flags mark that the two cheeks fell in the dream and that the two Roman battalions that plotted against him died. The fallen cheeks stand for the fallen plotters, so the dream is good only with both. Rabbi Yishmael is the Tanna Rabbi Yishmael ben Elisha, Ben Dama’s uncle. Bar Kappara saw his nose fall off, his two hands cut off and his two legs cut off; Rabbi read each favourably. One nose, two hands and two legs make five. -/
namespace Talmud.BenDamasFallenCheeks
open Catalog

def paragraph2 : List String := ["שאל", "בן", "דמא", "בן", "אחותו", "של", "ר'", "ישמעאל", "את", "ר'", "ישמעאל", "ראיתי", "שני", "לחיי", "שנשרו", "אמר", "שני", "גדודי", "רומי", "יעצו", "עליך", "רעה", "ומתו"]
def paragraph3 : List String := ["אמר", "ליה", "בר", "קפרא", "לרבי", "ראיתי", "חוטמי", "שנשר", "אמר", "ליה", "חרון", "אף", "נסתלק", "ממך", "אמר", "ליה", "ראיתי", "שני", "ידי", "שנחתכו", "אמר", "ליה", "לא", "תצטרך", "למעשה", "ידיך", "אמר", "ליה", "ראיתי", "ב'", "רגלי", "שנקטעו", "אמר", "ליה", "על", "סוס", "אתה", "רוכב", "חזאי", "דאמרי", "לי", "באדר", "מיתת", "וניסן", "לא", "חזית", "אמר", "ליה", "באדרותא", "מיתת", "ולא", "אתית", "לידי", "נסיון"]

def words : List String := paragraph2 ++ paragraph3
abbrev dreamSaved (cheeksFell plottersDied : Bool) : Bool := cheeksFell && plottersDied
abbrev limbsInDreams (nose hands legs : Nat) : Nat := nose + hands + legs

def inPassage (p : Person) : Bool :=
  if p = «ben-dama» then decide ((words.drop 1).take 2 = ["בן", "דמא"]) else
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 1 = ["ישמעאל"]) else
  if p = «bar-kappara» then decide ((words.drop 25).take 2 = ["בר", "קפרא"]) else
  if p = «rabi» then decide ((words.drop 27).take 1 = ["לרבי"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «ben-dama» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 16).take 7 = ["שני", "גדודי", "רומי", "יעצו", "עליך", "רעה", "ומתו"]) ∧
    (dreamSaved c d = true ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (n h l : Nat) :
    (inPassage «ben-dama» = true ∧
     inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «bar-kappara» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 39).take 4 = ["ראיתי", "שני", "ידי", "שנחתכו"]) ∧
    (n = 1 → h = 2 → l = 2 → limbsInDreams n h l = 5) := by
  refine ⟨by decide, ?_⟩
  unfold limbsInDreams
  omega

end Talmud.BenDamasFallenCheeks
