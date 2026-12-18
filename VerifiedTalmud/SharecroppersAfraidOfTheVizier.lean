import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 61b:13–14. The students before Rava initially discount collusion because the sharecropper does not normally deposit wine with Parzak the vizier. The flags represent habitual mutual deposits and fear of the owner. Rava answers that fear of Parzak’s household gives the sharecropper a separate reason to cover for them, so the wine is forbidden. -/
namespace Talmud.SharecroppersAfraidOfTheVizier
open Catalog

def paragraph13 : List String := ["דבי", "פרזק", "רופילא", "אותיבו", "חמרא", "גבי", "אריסייהו", "סבור", "רבנן", "קמיה", "דרבא", "למימר", "כי", "חיישינן", "לגומלין", "הני", "מילי", "היכא", "דקא", "מותיב", "האי", "גבי", "האי", "אבל", "הכא", "כיון", "דאריסיה", "לאו", "דרכיה", "לאותוביה", "בי", "פרזק", "רופילא", "לגומלין", "לא", "חיישינן"]
def paragraph14 : List String := ["אמר", "להו", "רבא", "אדרבה", "אפילו", "למ\"ד", "לא", "חיישינן", "לגומלין", "ה\"מ", "היכא", "דלא", "מירתת", "מיניה", "אבל", "הכא", "כיון", "דמירתת", "מיניה", "מחפי", "עליה", "זכותא"]

def words : List String := paragraph13 ++ paragraph14
abbrev forbiddenRabbis (habitual _afraid : Bool) : Bool := habitual
abbrev forbiddenRava (fearCollusion afraid : Bool) : Bool := fearCollusion || afraid

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 9).take 2 = ["קמיה", "דרבא"]) else
  if p = «parzak-the-vizier» then decide ((words.drop 1).take 2 = ["פרזק", "רופילא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «parzak-the-vizier» = true ∧
     inPassage «rava» = true ∧
     (words.drop 30).take 6 = ["בי", "פרזק", "רופילא", "לגומלין", "לא", "חיישינן"]) ∧
    (forbiddenRabbis false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «parzak-the-vizier» = true ∧
     inPassage «rava» = true ∧
     (words.drop 52).take 6 = ["כיון", "דמירתת", "מיניה", "מחפי", "עליה", "זכותא"]) ∧
    (forbiddenRava false true = true ∧ forbiddenRava false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SharecroppersAfraidOfTheVizier
